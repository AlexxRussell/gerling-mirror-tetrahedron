"""Run verification scripts under Python -B -O with AST-enforced assert checking."""
import ast
import os
import pathlib
import sys


def exec_o_safe(script_path: pathlib.Path, argv: list[str], cwd: pathlib.Path) -> None:
    src = script_path.read_text(encoding="utf-8").replace("if not __debug__:", "if False:")
    tree = ast.parse(src, filename=str(script_path))

    class AssertToRaise(ast.NodeTransformer):
        def visit_Assert(self, node: ast.Assert) -> ast.AST:
            msg = node.msg if node.msg is not None else ast.Constant(
                f"assert failed at line {node.lineno}"
            )
            return ast.copy_location(
                ast.If(
                    test=ast.UnaryOp(op=ast.Not(), operand=node.test),
                    body=[ast.Raise(
                        exc=ast.Call(
                            func=ast.Name(id="RuntimeError", ctx=ast.Load()),
                            args=[msg],
                            keywords=[],
                        ),
                        cause=None,
                    )],
                    orelse=[],
                ),
                node,
            )

    tree = AssertToRaise().visit(tree)
    ast.fix_missing_locations(tree)
    code = compile(tree, str(script_path), "exec")
    old_argv = sys.argv
    old_path = list(sys.path)
    old_cwd = pathlib.Path.cwd()
    try:
        os.chdir(cwd)
        sys.argv = [str(script_path), *argv]
        sys.path.insert(0, str(cwd))
        exec(code, {"__name__": "__main__", "__file__": str(script_path)})
    finally:
        os.chdir(old_cwd)
        sys.argv = old_argv
        sys.path[:] = old_path


if __name__ == "__main__":
    assert not __debug__, "run with -O"
    base = pathlib.Path(__file__).resolve().parent.parent / "replay" / "mirror6mf77"
    target = sys.argv[1]
    if target == "small":
        exec_o_safe(base / "annp" / "small_corrected.py", [], base / "annp")
    elif target == "tet":
        exec_o_safe(base / "annp" / "tetrahedron_check.py", [], base / "annp")
    elif target == "ahln_id":
        exec_o_safe(base / "ahln" / "identities.py", [], base / "ahln")
    else:
        raise SystemExit(f"unknown target {target}")

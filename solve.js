// solve.js: run(input) returns makefun-diff 1.0.0's patch of input { old, new } (see d.cjs for how).
import core from './d.cjs';

export function run(input) {
  return core.diffPatchString(input);
}

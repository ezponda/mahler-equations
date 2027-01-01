import CandidateII.Joint.LongGeneric

/-!
# The original genericity statements as cases of the parameterized ones

Article II, Section 3, and Corollary 5.13 (`ext:longer-test`). `LongScalar`, `LongZero`, `LongLift` and
`LongGeneric` repeat declarations of the stable library with the hypothesis `Long.LocalChain long`, or a part of
it, in the place of (K1)-(K3) (`II150.Local21`). Here the last original of each module is derived from its
repetition. The statement is written `type_of% @original`, so it is that of the original word for word.

* `firstLevel_original`: density of the kernels at Witt level zero (`II166.firstLevel`).
* `genericLayerZero_original`: the scalar coordinates at level zero (`II168.genericLayerZero`).
* `translate_original`: the kernels stabilize the relations (`II162.translate`).
* `generic_original`: Lemma 3.9 and Proposition 3.5 for one system of blocks (`II209.generic`).

The passage is `Long.localChain_of_local21`. (K1)-(K3) are the stronger hypothesis: (K2) excludes a solution of the
first two equations of (`ext:chain-test`), and `LocalChain` excludes only a solution of all of them. So the
originals are special cases, and `LocalChain True` is not equivalent to (K1)-(K3).

No external input.
-/

set_option autoImplicit false

noncomputable section
namespace CandidateII.Joint.Long

theorem firstLevel_original : type_of% @_root_.II166.firstLevel := by
  intros
  rename_i g a gp r rep w _ _ _ loc cop
  exact II166.firstLevel g a gp r rep w (localChain_of_local21 True loc).kernel cop

theorem genericLayerZero_original : type_of% @_root_.II168.genericLayerZero := by
  intros
  rename_i g a gp r rep w _ _ _ _ loc cop co
  exact II168.genericLayerZero g a gp r rep w (localChain_of_local21 _ loc) cop co

theorem translate_original : type_of% @_root_.II162.translate := by
  intros
  rename_i g a gp r rep w _ co cop test gen
  exact II162.translate g a gp r rep w co cop (fun i => left_ne_zero_of_mul (test.1 i)) gen

theorem generic_original : type_of% @_root_.II209.generic := by
  intros
  rename_i g a gp r rep w _ _ _ loc cop co
  exact II209.generic g a gp r rep w (localChain_of_local21 _ loc) cop co

end CandidateII.Joint.Long

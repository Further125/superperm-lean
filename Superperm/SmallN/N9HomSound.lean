import Superperm.SmallN.N9DualCert
import Superperm.SmallN.N9MacroSound
import Superperm.SmallN.N9HomCore
import Superperm.SmallN.N9HomSeg
import Superperm.SmallN.N9HomData0
import Superperm.SmallN.N9HomData1
import Superperm.SmallN.N9HomData2
import Superperm.SmallN.N9HomData3
import Superperm.SmallN.N9HomData4
import Superperm.SmallN.N9HomData5
import Superperm.SmallN.N9HomData6
import Superperm.SmallN.N9HomData7

/-!
# Unified Pure-Kernel Soundness of the `n = 9` Witness-Tree Homomorphism (`r18_d02`, `ρ = 9/203`)

Assembles all 8 balanced pure-kernel verified witness-tree shards (`N9HomData0..7`,
totaling `759,697` nodes / `4.58 MB` hex) together with the 6 depth-1 nodes and root node
to prove:

1. `rootH_tree_sound`: exact `TreeSound idPerm36 0 0 0 0 15` over the entire `ROOT-H` tree.
2. `treeSound_implies_macroTreeSound`: exact lift to `N9MacroSound`'s
   `(g9, gh9, gh29, rowTmpl9, rowKey9, bokStep9)` macro-walk with arbitrary left-multiplication
   `nu0 ∈ S_9` (`rowKey9_left_inv`) and arbitrary superset history `H` (monotonicity).
3. `all_6_roots_sound`: **`ROOT-H` subsumes ALL 6 roots (`H, C3, C2, I0, I1, I2`)**.
4. `n9_macro_walk_dual_bound`: every valid macro-walk from any of the 6 roots satisfies
   `203 * walkCost - 9 * walkCov ≥ -136` (with zero-sorry compatibility with `N9CertSound`).
5. `lower_nine_408470_of_n9_macro_embed`: direct bridge from any `IsSuperpermutation 9 w`
   macro-walk embedding to `Almanac.LowerBoundAt 9 408470`.
-/

namespace Superperm.SmallN.N9HomSound

open Superperm.SmallN.N9DualCert Superperm.SmallN.N9MacroSound Superperm.SmallN.N9HomCore Superperm.SmallN.N9HomSeg

/-! ## 1. Shard Soundness Extraction (`N9HomData0..7` → `TreeSound`) -/

private theorem shard0_frames_eq : N9HomData0.frames = [⟨35992577136, 54116892689597008307234832, 2, 0, 4, 14⟩] :=
  eqFrames_eq (by decide +kernel)

private theorem shard0_all_inv :
    ∀ f ∈ N9HomData0.frames, FrameInv f := by
  intro f hf
  rw [shard0_frames_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
  intro i hi
  match i with
  | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
  | n + 2 => dsimp only at hi; omega

theorem shard0_sound (f : Frame) (hf : f ∈ N9HomData0.frames) :
    TreeSound f.nu f.stk f.depth f.lt f.s f.maxA :=
  checkLoop_sound 102189 0 0 N9HomData0.chunks N9HomData0.frames
    N9HomData0.ok shard0_all_inv f hf

private theorem shard1_frames_eq : N9HomData1.frames = [⟨10575157296, 46863337771910877626398080, 2, 0, 6, 14⟩] :=
  eqFrames_eq (by decide +kernel)

private theorem shard1_all_inv :
    ∀ f ∈ N9HomData1.frames, FrameInv f := by
  intro f hf
  rw [shard1_frames_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  subst hf
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
  intro i hi
  match i with
  | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
  | n + 2 => dsimp only at hi; omega

theorem shard1_sound (f : Frame) (hf : f ∈ N9HomData1.frames) :
    TreeSound f.nu f.stk f.depth f.lt f.s f.maxA :=
  checkLoop_sound 95643 0 0 N9HomData1.chunks N9HomData1.frames
    N9HomData1.ok shard1_all_inv f hf

private theorem shard2_frames_eq : N9HomData2.frames = [⟨13497685776, 54116892689596595990374416, 2, 0, 3, 14⟩, ⟨26962199376, 50490115230752690266325328, 2, 0, 2, 14⟩, ⟨10794308976, 50490115230752277949464912, 2, 0, 1, 14⟩, ⟨5236941936, 35983005395380044520695168, 2, 2, 5, 14⟩] :=
  eqFrames_eq (by decide +kernel)

private theorem shard2_all_inv :
    ∀ f ∈ N9HomData2.frames, FrameInv f := by
  intro f hf
  rw [shard2_frames_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with hf | hf | hf | hf
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega

theorem shard2_sound (f : Frame) (hf : f ∈ N9HomData2.frames) :
    TreeSound f.nu f.stk f.depth f.lt f.s f.maxA :=
  checkLoop_sound 94947 0 0 N9HomData2.chunks N9HomData2.frames
    N9HomData2.ok shard2_all_inv f hf

private theorem shard3_frames_eq : N9HomData3.frames = [⟨22400229696, 54116892689597420624095248, 2, 0, 5, 14⟩, ⟨17568392016, 50490115230753927216906576, 2, 0, 5, 14⟩, ⟨10524825216, 46863337771908816042096000, 2, 0, 1, 14⟩] :=
  eqFrames_eq (by decide +kernel)

private theorem shard3_all_inv :
    ∀ f ∈ N9HomData3.frames, FrameInv f := by
  intro f hf
  rw [shard3_frames_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with hf | hf | hf
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega

theorem shard3_sound (f : Frame) (hf : f ∈ N9HomData3.frames) :
    TreeSound f.nu f.stk f.depth f.lt f.s f.maxA :=
  checkLoop_sound 94058 0 0 N9HomData3.chunks N9HomData3.frames
    N9HomData3.ok shard3_all_inv f hf

private theorem shard4_frames_eq : N9HomData4.frames = [⟨10811160336, 54116892689597832940955664, 2, 0, 6, 14⟩, ⟨10760828016, 54116892689595771356653584, 2, 0, 1, 14⟩, ⟨36024952176, 50490115230753514900046160, 2, 0, 4, 14⟩, ⟨4940187696, 46863337771909640675816832, 2, 0, 3, 14⟩] :=
  eqFrames_eq (by decide +kernel)

private theorem shard4_all_inv :
    ∀ f ∈ N9HomData4.frames, FrameInv f := by
  intro f hf
  rw [shard4_frames_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with hf | hf | hf | hf
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega

theorem shard4_sound (f : Frame) (hf : f ∈ N9HomData4.frames) :
    TreeSound f.nu f.stk f.depth f.lt f.s f.maxA :=
  checkLoop_sound 94022 0 0 N9HomData4.chunks N9HomData4.frames
    N9HomData4.ok shard4_all_inv f hf

private theorem shard5_frames_eq : N9HomData5.frames = [⟨27232731456, 54116892689596183673514000, 2, 0, 2, 14⟩, ⟨22585831776, 43236560313065736847505424, 2, 0, 2, 14⟩, ⟨36329042496, 39609782854223918470226256, 2, 2, 6, 14⟩] :=
  eqFrames_eq (by decide +kernel)

private theorem shard5_all_inv :
    ∀ f ∈ N9HomData5.frames, FrameInv f := by
  intro f hf
  rw [shard5_frames_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with hf | hf | hf
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega

theorem shard5_sound (f : Frame) (hf : f ∈ N9HomData5.frames) :
    TreeSound f.nu f.stk f.depth f.lt f.s f.maxA :=
  checkLoop_sound 93723 0 0 N9HomData5.chunks N9HomData5.frames
    N9HomData5.ok shard5_all_inv f hf

private theorem shard6_frames_eq : N9HomData6.frames = [⟨4924524336, 50490115230753102583185744, 2, 0, 3, 14⟩, ⟨36261082656, 43236560313065324530645008, 2, 0, 1, 14⟩, ⟨31743771936, 39609782854223093836505424, 2, 0, 4, 14⟩, ⟨26075493456, 39609782854222269202784592, 2, 0, 2, 14⟩, ⟨36312266016, 39609782854221856885924176, 2, 0, 1, 14⟩] :=
  eqFrames_eq (by decide +kernel)

private theorem shard6_all_inv :
    ∀ f ∈ N9HomData6.frames, FrameInv f := by
  intro f hf
  rw [shard6_frames_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with hf | hf | hf | hf | hf
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega

theorem shard6_sound (f : Frame) (hf : f ∈ N9HomData6.frames) :
    TreeSound f.nu f.stk f.depth f.lt f.s f.maxA :=
  checkLoop_sound 92673 0 0 N9HomData6.chunks N9HomData6.frames
    N9HomData6.ok shard6_all_inv f hf

private theorem shard7_frames_eq : N9HomData7.frames = [⟨13548015936, 54116892689598657574676496, 2, 0, 8, 14⟩, ⟨27132068976, 54116892689598245257816080, 2, 0, 7, 14⟩, ⟨26895091056, 50490115230754751850627408, 2, 0, 7, 14⟩, ⟨10827863856, 50490115230754339533766992, 2, 0, 6, 14⟩, ⟨17585099616, 46863337771910465309537664, 2, 0, 5, 14⟩, ⟨31461549696, 46863337771910052992677248, 2, 0, 4, 14⟩, ⟨22684005216, 46863337771909228358956416, 2, 0, 2, 14⟩, ⟨36344967696, 43236560313067386114947088, 2, 1, 6, 14⟩, ⟨18027598176, 43236560313066973798086672, 2, 0, 5, 14⟩, ⟨31428150816, 43236560313066561481226256, 2, 0, 4, 14⟩, ⟨15140733456, 43236560313066149164365840, 2, 0, 3, 14⟩, ⟨26109048096, 39609782854224330787086672, 2, 2, 7, 14⟩, ⟨5142701136, 39609782854223506153365840, 2, 1, 5, 14⟩, ⟨15124009536, 39609782854222681519645008, 2, 0, 3, 14⟩, ⟨10055923776, 35983005395380456837555584, 2, 2, 6, 14⟩, ⟨23153813376, 35983005395379632203834752, 2, 1, 4, 14⟩, ⟨13544855616, 35983005395379219886974336, 2, 0, 3, 14⟩, ⟨26175755376, 35983005395378807570113920, 2, 0, 2, 14⟩, ⟨10005591936, 35983005395378395253253504, 2, 0, 1, 14⟩] :=
  eqFrames_eq (by decide +kernel)

private theorem shard7_all_inv :
    ∀ f ∈ N9HomData7.frames, FrameInv f := by
  intro f hf
  rw [shard7_frames_eq] at hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf | hf
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega
  · subst hf
    refine ⟨by decide +kernel, by decide +kernel, ?_, by decide, by decide, by decide⟩
    intro i hi
    match i with
    | 0 | 1 => exact ⟨by decide +kernel, by decide +kernel⟩
    | n + 2 => dsimp only at hi; omega

theorem shard7_sound (f : Frame) (hf : f ∈ N9HomData7.frames) :
    TreeSound f.nu f.stk f.depth f.lt f.s f.maxA :=
  checkLoop_sound 92435 0 0 N9HomData7.chunks N9HomData7.frames
    N9HomData7.ok shard7_all_inv f hf

/-! ## 2. Exact Assembly of `rootH_tree_sound` (Root + 6 Depth-1 + 40 Depth-2 Subtrees) -/

private theorem d1_ell15_sound :
    TreeSound (compose36 idPerm36 (posStep 14))
      (Nat.lor (Nat.shiftLeft 0 43) (Nat.lor idPerm36 (Nat.shiftLeft (15 * 6 - 1) 36)))
      1 (bokType9 15) (15 + 0 - 9) 14 := by
  have hnu_eq : compose36 idPerm36 (posStep 14) = 31763671056 := by decide +kernel
  have hstk_eq : Nat.lor (Nat.shiftLeft 0 43) (Nat.lor idPerm36 (Nat.shiftLeft (15 * 6 - 1) 36)) = 6152378397200 := by decide +kernel
  have hlt_eq : bokType9 15 = 2 := by decide
  rw [hnu_eq, hstk_eq, hlt_eq, show 15 + 0 - 9 = 6 by decide]
  refine TreeSound.mk 11 0 (by decide) (fun h => by omega) ?_ ?_ ?_ ?_ ?_
  · intro _
    refine ⟨by decide, ⟨0, by decide, 13, ?_, ?_⟩⟩
    · change 13 < Nat.shiftRight (stkEntry 6152378397200 0) 36; decide +kernel
    · have hrow : rowEq36 (compose36 31763671056 (rtGPow (11 * 6 + 0)))
          (compose36 (Nat.land (stkEntry 6152378397200 0) 0xfffffffff) (rtGPow 13)) 3 = true := by decide +kernel
      have hs := rowEq36_sound (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hrow
      rw [show (11 * 6 + 0) / 6 = 11 by decide, show (11 * 6 + 0) % 6 = 0 by decide] at hs
      exact hs.symm
  · intro ell h1 h2 hnb
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact absurd (by decide : bokStep9 2 12 = none) hnb
    · exact absurd (by decide : bokStep9 2 13 = none) hnb
    · exact absurd (by decide : bokStep9 2 14 = none) hnb
  · intro ell h1 h2 hnb hpc hgt
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · have hm : Frame.mk 10760828016 54116892689595771356653584 2 0 1 14 ∈ N9HomData4.frames := by rw [shard4_frames_eq]; simp
      have hs := shard4_sound _ hm
      have hnu : compose36 31763671056 (posStep (4 - 1)) = 10760828016 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 6152378397200 43) (Nat.lor 31763671056 (Nat.shiftLeft (4 * 6 - 1) 36)) = 54116892689595771356653584 := by decide +kernel
      have hbt : bokType9 4 = 0 := by decide
      rw [hnu, hst, hbt, show 4 + 6 - 9 = 1 by decide]; exact hs
    · have hm : Frame.mk 27232731456 54116892689596183673514000 2 0 2 14 ∈ N9HomData5.frames := by rw [shard5_frames_eq]; simp
      have hs := shard5_sound _ hm
      have hnu : compose36 31763671056 (posStep (5 - 1)) = 27232731456 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 6152378397200 43) (Nat.lor 31763671056 (Nat.shiftLeft (5 * 6 - 1) 36)) = 54116892689596183673514000 := by decide +kernel
      have hbt : bokType9 5 = 0 := by decide
      rw [hnu, hst, hbt, show 5 + 6 - 9 = 2 by decide]; exact hs
    · have hm : Frame.mk 13497685776 54116892689596595990374416 2 0 3 14 ∈ N9HomData2.frames := by rw [shard2_frames_eq]; simp
      have hs := shard2_sound _ hm
      have hnu : compose36 31763671056 (posStep (6 - 1)) = 13497685776 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 6152378397200 43) (Nat.lor 31763671056 (Nat.shiftLeft (6 * 6 - 1) 36)) = 54116892689596595990374416 := by decide +kernel
      have hbt : bokType9 6 = 0 := by decide
      rw [hnu, hst, hbt, show 6 + 6 - 9 = 3 by decide]; exact hs
    · have hm : Frame.mk 35992577136 54116892689597008307234832 2 0 4 14 ∈ N9HomData0.frames := by rw [shard0_frames_eq]; simp
      have hs := shard0_sound _ hm
      have hnu : compose36 31763671056 (posStep (7 - 1)) = 35992577136 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 6152378397200 43) (Nat.lor 31763671056 (Nat.shiftLeft (7 * 6 - 1) 36)) = 54116892689597008307234832 := by decide +kernel
      have hbt : bokType9 7 = 0 := by decide
      rw [hnu, hst, hbt, show 7 + 6 - 9 = 4 by decide]; exact hs
    · have hm : Frame.mk 22400229696 54116892689597420624095248 2 0 5 14 ∈ N9HomData3.frames := by rw [shard3_frames_eq]; simp
      have hs := shard3_sound _ hm
      have hnu : compose36 31763671056 (posStep (8 - 1)) = 22400229696 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 6152378397200 43) (Nat.lor 31763671056 (Nat.shiftLeft (8 * 6 - 1) 36)) = 54116892689597420624095248 := by decide +kernel
      have hbt : bokType9 8 = 0 := by decide
      rw [hnu, hst, hbt, show 8 + 6 - 9 = 5 by decide]; exact hs
    · have hm : Frame.mk 10811160336 54116892689597832940955664 2 0 6 14 ∈ N9HomData4.frames := by rw [shard4_frames_eq]; simp
      have hs := shard4_sound _ hm
      have hnu : compose36 31763671056 (posStep (9 - 1)) = 10811160336 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 6152378397200 43) (Nat.lor 31763671056 (Nat.shiftLeft (9 * 6 - 1) 36)) = 54116892689597832940955664 := by decide +kernel
      have hbt : bokType9 9 = 0 := by decide
      rw [hnu, hst, hbt, show 9 + 6 - 9 = 6 by decide]; exact hs
    · have hm : Frame.mk 27132068976 54116892689598245257816080 2 0 7 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 31763671056 (posStep (10 - 1)) = 27132068976 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 6152378397200 43) (Nat.lor 31763671056 (Nat.shiftLeft (10 * 6 - 1) 36)) = 54116892689598245257816080 := by decide +kernel
      have hbt : bokType9 10 = 0 := by decide
      rw [hnu, hst, hbt, show 10 + 6 - 9 = 7 by decide]; exact hs
    · have hm : Frame.mk 13548015936 54116892689598657574676496 2 0 8 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 31763671056 (posStep (11 - 1)) = 13548015936 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 6152378397200 43) (Nat.lor 31763671056 (Nat.shiftLeft (11 * 6 - 1) 36)) = 54116892689598657574676496 := by decide +kernel
      have hbt : bokType9 11 = 0 := by decide
      rw [hnu, hst, hbt, show 11 + 6 - 9 = 8 by decide]; exact hs
    · exact absurd (by decide : bokStep9 2 12 = none) hnb
    · exact absurd (by decide : bokStep9 2 13 = none) hnb
    · exact absurd (by decide : bokStep9 2 14 = none) hnb
  · intro ell h1 h2 hnb
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact absurd (by decide : bokStep9 2 13 = none) hnb
    · exact absurd (by decide : bokStep9 2 14 = none) hnb
  · intro ell h1 h2 hnb hnc hgt
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact absurd (by decide : bokStep9 2 13 = none) hnb
    · exact absurd (by decide : bokStep9 2 14 = none) hnb

private theorem d1_ell14_sound :
    TreeSound (compose36 idPerm36 (posStep 13))
      (Nat.lor (Nat.shiftLeft 0 43) (Nat.lor idPerm36 (Nat.shiftLeft (14 * 6 - 1) 36)))
      1 (bokType9 14) (14 + 0 - 9) 14 := by
  have hnu_eq : compose36 idPerm36 (posStep 13) = 13563740496 := by decide +kernel
  have hstk_eq : Nat.lor (Nat.shiftLeft 0 43) (Nat.lor idPerm36 (Nat.shiftLeft (14 * 6 - 1) 36)) = 5740061536784 := by decide +kernel
  have hlt_eq : bokType9 14 = 2 := by decide
  rw [hnu_eq, hstk_eq, hlt_eq, show 14 + 0 - 9 = 5 by decide]
  refine TreeSound.mk 11 0 (by decide) (fun h => by omega) ?_ ?_ ?_ ?_ ?_
  · intro _
    refine ⟨by decide, ⟨0, by decide, 7, ?_, ?_⟩⟩
    · change 7 < Nat.shiftRight (stkEntry 5740061536784 0) 36; decide +kernel
    · have hrow : rowEq36 (compose36 13563740496 (rtGPow (11 * 6 + 0)))
          (compose36 (Nat.land (stkEntry 5740061536784 0) 0xfffffffff) (rtGPow 7)) 3 = true := by decide +kernel
      have hs := rowEq36_sound (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hrow
      rw [show (11 * 6 + 0) / 6 = 11 by decide, show (11 * 6 + 0) % 6 = 0 by decide] at hs
      exact hs.symm
  · intro ell h1 h2 hnb
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact absurd (by decide : bokStep9 2 12 = none) hnb
    · exact absurd (by decide : bokStep9 2 13 = none) hnb
    · exact absurd (by decide : bokStep9 2 14 = none) hnb
  · intro ell h1 h2 hnb hpc hgt
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · have hm : Frame.mk 10794308976 50490115230752277949464912 2 0 1 14 ∈ N9HomData2.frames := by rw [shard2_frames_eq]; simp
      have hs := shard2_sound _ hm
      have hnu : compose36 13563740496 (posStep (5 - 1)) = 10794308976 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 5740061536784 43) (Nat.lor 13563740496 (Nat.shiftLeft (5 * 6 - 1) 36)) = 50490115230752277949464912 := by decide +kernel
      have hbt : bokType9 5 = 0 := by decide
      rw [hnu, hst, hbt, show 5 + 5 - 9 = 1 by decide]; exact hs
    · have hm : Frame.mk 26962199376 50490115230752690266325328 2 0 2 14 ∈ N9HomData2.frames := by rw [shard2_frames_eq]; simp
      have hs := shard2_sound _ hm
      have hnu : compose36 13563740496 (posStep (6 - 1)) = 26962199376 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 5740061536784 43) (Nat.lor 13563740496 (Nat.shiftLeft (6 * 6 - 1) 36)) = 50490115230752690266325328 := by decide +kernel
      have hbt : bokType9 6 = 0 := by decide
      rw [hnu, hst, hbt, show 6 + 5 - 9 = 2 by decide]; exact hs
    · have hm : Frame.mk 4924524336 50490115230753102583185744 2 0 3 14 ∈ N9HomData6.frames := by rw [shard6_frames_eq]; simp
      have hs := shard6_sound _ hm
      have hnu : compose36 13563740496 (posStep (7 - 1)) = 4924524336 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 5740061536784 43) (Nat.lor 13563740496 (Nat.shiftLeft (7 * 6 - 1) 36)) = 50490115230753102583185744 := by decide +kernel
      have hbt : bokType9 7 = 0 := by decide
      rw [hnu, hst, hbt, show 7 + 5 - 9 = 3 by decide]; exact hs
    · have hm : Frame.mk 36024952176 50490115230753514900046160 2 0 4 14 ∈ N9HomData4.frames := by rw [shard4_frames_eq]; simp
      have hs := shard4_sound _ hm
      have hnu : compose36 13563740496 (posStep (8 - 1)) = 36024952176 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 5740061536784 43) (Nat.lor 13563740496 (Nat.shiftLeft (8 * 6 - 1) 36)) = 50490115230753514900046160 := by decide +kernel
      have hbt : bokType9 8 = 0 := by decide
      rw [hnu, hst, hbt, show 8 + 5 - 9 = 4 by decide]; exact hs
    · have hm : Frame.mk 17568392016 50490115230753927216906576 2 0 5 14 ∈ N9HomData3.frames := by rw [shard3_frames_eq]; simp
      have hs := shard3_sound _ hm
      have hnu : compose36 13563740496 (posStep (9 - 1)) = 17568392016 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 5740061536784 43) (Nat.lor 13563740496 (Nat.shiftLeft (9 * 6 - 1) 36)) = 50490115230753927216906576 := by decide +kernel
      have hbt : bokType9 9 = 0 := by decide
      rw [hnu, hst, hbt, show 9 + 5 - 9 = 5 by decide]; exact hs
    · have hm : Frame.mk 10827863856 50490115230754339533766992 2 0 6 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 13563740496 (posStep (10 - 1)) = 10827863856 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 5740061536784 43) (Nat.lor 13563740496 (Nat.shiftLeft (10 * 6 - 1) 36)) = 50490115230754339533766992 := by decide +kernel
      have hbt : bokType9 10 = 0 := by decide
      rw [hnu, hst, hbt, show 10 + 5 - 9 = 6 by decide]; exact hs
    · have hm : Frame.mk 26895091056 50490115230754751850627408 2 0 7 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 13563740496 (posStep (11 - 1)) = 26895091056 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 5740061536784 43) (Nat.lor 13563740496 (Nat.shiftLeft (11 * 6 - 1) 36)) = 50490115230754751850627408 := by decide +kernel
      have hbt : bokType9 11 = 0 := by decide
      rw [hnu, hst, hbt, show 11 + 5 - 9 = 7 by decide]; exact hs
    · exact absurd (by decide : bokStep9 2 12 = none) hnb
    · exact absurd (by decide : bokStep9 2 13 = none) hnb
    · exact absurd (by decide : bokStep9 2 14 = none) hnb
  · intro ell h1 h2 hnb
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact absurd (by decide : bokStep9 2 14 = none) hnb
  · intro ell h1 h2 hnb hnc hgt
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · exact absurd (by decide : bokStep9 2 14 = none) hnb

private theorem d1_ell13_sound :
    TreeSound (compose36 idPerm36 (posStep 12))
      (Nat.lor (Nat.shiftLeft 0 43) (Nat.lor idPerm36 (Nat.shiftLeft (13 * 6 - 1) 36)))
      1 (bokType9 13) (13 + 0 - 9) 14 := by
  have hnu_eq : compose36 idPerm36 (posStep 12) = 26863629696 := by decide +kernel
  have hstk_eq : Nat.lor (Nat.shiftLeft 0 43) (Nat.lor idPerm36 (Nat.shiftLeft (13 * 6 - 1) 36)) = 5327744676368 := by decide +kernel
  have hlt_eq : bokType9 13 = 2 := by decide
  rw [hnu_eq, hstk_eq, hlt_eq, show 13 + 0 - 9 = 4 by decide]
  refine TreeSound.mk 11 0 (by decide) (fun h => by omega) ?_ ?_ ?_ ?_ ?_
  · intro _
    refine ⟨by decide, ⟨0, by decide, 1, ?_, ?_⟩⟩
    · change 1 < Nat.shiftRight (stkEntry 5327744676368 0) 36; decide +kernel
    · have hrow : rowEq36 (compose36 26863629696 (rtGPow (11 * 6 + 0)))
          (compose36 (Nat.land (stkEntry 5327744676368 0) 0xfffffffff) (rtGPow 1)) 3 = true := by decide +kernel
      have hs := rowEq36_sound (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hrow
      rw [show (11 * 6 + 0) / 6 = 11 by decide, show (11 * 6 + 0) % 6 = 0 by decide] at hs
      exact hs.symm
  · intro ell h1 h2 hnb
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact absurd (by decide : bokStep9 2 12 = none) hnb
    · exact absurd (by decide : bokStep9 2 13 = none) hnb
    · exact absurd (by decide : bokStep9 2 14 = none) hnb
  · intro ell h1 h2 hnb hpc hgt
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hm : Frame.mk 10524825216 46863337771908816042096000 2 0 1 14 ∈ N9HomData3.frames := by rw [shard3_frames_eq]; simp
      have hs := shard3_sound _ hm
      have hnu : compose36 26863629696 (posStep (6 - 1)) = 10524825216 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 5327744676368 43) (Nat.lor 26863629696 (Nat.shiftLeft (6 * 6 - 1) 36)) = 46863337771908816042096000 := by decide +kernel
      have hbt : bokType9 6 = 0 := by decide
      rw [hnu, hst, hbt, show 6 + 4 - 9 = 1 by decide]; exact hs
    · have hm : Frame.mk 22684005216 46863337771909228358956416 2 0 2 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 26863629696 (posStep (7 - 1)) = 22684005216 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 5327744676368 43) (Nat.lor 26863629696 (Nat.shiftLeft (7 * 6 - 1) 36)) = 46863337771909228358956416 := by decide +kernel
      have hbt : bokType9 7 = 0 := by decide
      rw [hnu, hst, hbt, show 7 + 4 - 9 = 2 by decide]; exact hs
    · have hm : Frame.mk 4940187696 46863337771909640675816832 2 0 3 14 ∈ N9HomData4.frames := by rw [shard4_frames_eq]; simp
      have hs := shard4_sound _ hm
      have hnu : compose36 26863629696 (posStep (8 - 1)) = 4940187696 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 5327744676368 43) (Nat.lor 26863629696 (Nat.shiftLeft (8 * 6 - 1) 36)) = 46863337771909640675816832 := by decide +kernel
      have hbt : bokType9 8 = 0 := by decide
      rw [hnu, hst, hbt, show 8 + 4 - 9 = 3 by decide]; exact hs
    · have hm : Frame.mk 31461549696 46863337771910052992677248 2 0 4 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 26863629696 (posStep (9 - 1)) = 31461549696 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 5327744676368 43) (Nat.lor 26863629696 (Nat.shiftLeft (9 * 6 - 1) 36)) = 46863337771910052992677248 := by decide +kernel
      have hbt : bokType9 9 = 0 := by decide
      rw [hnu, hst, hbt, show 9 + 4 - 9 = 4 by decide]; exact hs
    · have hm : Frame.mk 17585099616 46863337771910465309537664 2 0 5 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 26863629696 (posStep (10 - 1)) = 17585099616 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 5327744676368 43) (Nat.lor 26863629696 (Nat.shiftLeft (10 * 6 - 1) 36)) = 46863337771910465309537664 := by decide +kernel
      have hbt : bokType9 10 = 0 := by decide
      rw [hnu, hst, hbt, show 10 + 4 - 9 = 5 by decide]; exact hs
    · have hm : Frame.mk 10575157296 46863337771910877626398080 2 0 6 14 ∈ N9HomData1.frames := by rw [shard1_frames_eq]; simp
      have hs := shard1_sound _ hm
      have hnu : compose36 26863629696 (posStep (11 - 1)) = 10575157296 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 5327744676368 43) (Nat.lor 26863629696 (Nat.shiftLeft (11 * 6 - 1) 36)) = 46863337771910877626398080 := by decide +kernel
      have hbt : bokType9 11 = 0 := by decide
      rw [hnu, hst, hbt, show 11 + 4 - 9 = 6 by decide]; exact hs
    · exact absurd (by decide : bokStep9 2 12 = none) hnb
    · exact absurd (by decide : bokStep9 2 13 = none) hnb
    · exact absurd (by decide : bokStep9 2 14 = none) hnb
  · intro ell h1 h2 hnb
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  · intro ell h1 h2 hnb hnc hgt
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

private theorem d1_ell12_sound :
    TreeSound (compose36 idPerm36 (posStep 11))
      (Nat.lor (Nat.shiftLeft 0 43) (Nat.lor idPerm36 (Nat.shiftLeft (12 * 6 - 1) 36)))
      1 (bokType9 12) (12 + 0 - 9) 14 := by
  have hnu_eq : compose36 idPerm36 (posStep 11) = 10559436816 := by decide +kernel
  have hstk_eq : Nat.lor (Nat.shiftLeft 0 43) (Nat.lor idPerm36 (Nat.shiftLeft (12 * 6 - 1) 36)) = 4915427815952 := by decide +kernel
  have hlt_eq : bokType9 12 = 1 := by decide
  rw [hnu_eq, hstk_eq, hlt_eq, show 12 + 0 - 9 = 3 by decide]
  refine TreeSound.mk 11 5 (by decide) (fun h => by omega) ?_ ?_ ?_ ?_ ?_
  · intro _
    refine ⟨by decide, ⟨0, by decide, 0, ?_, ?_⟩⟩
    · change 0 < Nat.shiftRight (stkEntry 4915427815952 0) 36; decide +kernel
    · have hrow : rowEq36 (compose36 10559436816 (rtGPow (11 * 6 + 5)))
          (compose36 (Nat.land (stkEntry 4915427815952 0) 0xfffffffff) (rtGPow 0)) 0 = true := by decide +kernel
      have hs := rowEq36_sound (by decide +kernel) (by decide +kernel) (by decide) (by decide) (by decide) hrow
      rw [show (11 * 6 + 5) / 6 = 11 by decide, show (11 * 6 + 5) % 6 = 5 by decide] at hs
      exact hs.symm
  · intro ell h1 h2 hnb
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact absurd (by decide : bokStep9 1 13 = none) hnb
    · exact absurd (by decide : bokStep9 1 14 = none) hnb
  · intro ell h1 h2 hnb hpc hgt
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hm : Frame.mk 36261082656 43236560313065324530645008 2 0 1 14 ∈ N9HomData6.frames := by rw [shard6_frames_eq]; simp
      have hs := shard6_sound _ hm
      have hnu : compose36 10559436816 (posStep (7 - 1)) = 36261082656 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4915427815952 43) (Nat.lor 10559436816 (Nat.shiftLeft (7 * 6 - 1) 36)) = 43236560313065324530645008 := by decide +kernel
      have hbt : bokType9 7 = 0 := by decide
      rw [hnu, hst, hbt, show 7 + 3 - 9 = 1 by decide]; exact hs
    · have hm : Frame.mk 22585831776 43236560313065736847505424 2 0 2 14 ∈ N9HomData5.frames := by rw [shard5_frames_eq]; simp
      have hs := shard5_sound _ hm
      have hnu : compose36 10559436816 (posStep (8 - 1)) = 22585831776 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4915427815952 43) (Nat.lor 10559436816 (Nat.shiftLeft (8 * 6 - 1) 36)) = 43236560313065736847505424 := by decide +kernel
      have hbt : bokType9 8 = 0 := by decide
      rw [hnu, hst, hbt, show 8 + 3 - 9 = 2 by decide]; exact hs
    · have hm : Frame.mk 15140733456 43236560313066149164365840 2 0 3 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 10559436816 (posStep (9 - 1)) = 15140733456 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4915427815952 43) (Nat.lor 10559436816 (Nat.shiftLeft (9 * 6 - 1) 36)) = 43236560313066149164365840 := by decide +kernel
      have hbt : bokType9 9 = 0 := by decide
      rw [hnu, hst, hbt, show 9 + 3 - 9 = 3 by decide]; exact hs
    · have hm : Frame.mk 31428150816 43236560313066561481226256 2 0 4 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 10559436816 (posStep (10 - 1)) = 31428150816 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4915427815952 43) (Nat.lor 10559436816 (Nat.shiftLeft (10 * 6 - 1) 36)) = 43236560313066561481226256 := by decide +kernel
      have hbt : bokType9 10 = 0 := by decide
      rw [hnu, hst, hbt, show 10 + 3 - 9 = 4 by decide]; exact hs
    · have hm : Frame.mk 18027598176 43236560313066973798086672 2 0 5 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 10559436816 (posStep (11 - 1)) = 18027598176 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4915427815952 43) (Nat.lor 10559436816 (Nat.shiftLeft (11 * 6 - 1) 36)) = 43236560313066973798086672 := by decide +kernel
      have hbt : bokType9 11 = 0 := by decide
      rw [hnu, hst, hbt, show 11 + 3 - 9 = 5 by decide]; exact hs
    · have hm : Frame.mk 36344967696 43236560313067386114947088 2 1 6 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 10559436816 (posStep (12 - 1)) = 36344967696 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4915427815952 43) (Nat.lor 10559436816 (Nat.shiftLeft (12 * 6 - 1) 36)) = 43236560313067386114947088 := by decide +kernel
      have hbt : bokType9 12 = 1 := by decide
      rw [hnu, hst, hbt, show 12 + 3 - 9 = 6 by decide]; exact hs
    · exact absurd (by decide : bokStep9 1 13 = none) hnb
    · exact absurd (by decide : bokStep9 1 14 = none) hnb
  · intro ell h1 h2 hnb
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  · intro ell h1 h2 hnb hnc hgt
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

private theorem d1_ell11_sound :
    TreeSound (compose36 idPerm36 (posStep 10))
      (Nat.lor (Nat.shiftLeft 0 43) (Nat.lor idPerm36 (Nat.shiftLeft (11 * 6 - 1) 36)))
      1 (bokType9 11) (11 + 0 - 9) 14 := by
  have hnu_eq : compose36 idPerm36 (posStep 10) = 18121974096 := by decide +kernel
  have hstk_eq : Nat.lor (Nat.shiftLeft 0 43) (Nat.lor idPerm36 (Nat.shiftLeft (11 * 6 - 1) 36)) = 4503110955536 := by decide +kernel
  have hlt_eq : bokType9 11 = 0 := by decide
  rw [hnu_eq, hstk_eq, hlt_eq, show 11 + 0 - 9 = 2 by decide]
  refine TreeSound.mk 14 6 (by decide) (fun h => by omega) ?_ ?_ ?_ ?_ ?_
  · intro hlt; omega
  · intro ell h1 h2 hnb
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
  · intro ell h1 h2 hnb hpc hgt
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hm : Frame.mk 36312266016 39609782854221856885924176 2 0 1 14 ∈ N9HomData6.frames := by rw [shard6_frames_eq]; simp
      have hs := shard6_sound _ hm
      have hnu : compose36 18121974096 (posStep (8 - 1)) = 36312266016 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4503110955536 43) (Nat.lor 18121974096 (Nat.shiftLeft (8 * 6 - 1) 36)) = 39609782854221856885924176 := by decide +kernel
      have hbt : bokType9 8 = 0 := by decide
      rw [hnu, hst, hbt, show 8 + 2 - 9 = 1 by decide]; exact hs
    · have hm : Frame.mk 26075493456 39609782854222269202784592 2 0 2 14 ∈ N9HomData6.frames := by rw [shard6_frames_eq]; simp
      have hs := shard6_sound _ hm
      have hnu : compose36 18121974096 (posStep (9 - 1)) = 26075493456 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4503110955536 43) (Nat.lor 18121974096 (Nat.shiftLeft (9 * 6 - 1) 36)) = 39609782854222269202784592 := by decide +kernel
      have hbt : bokType9 9 = 0 := by decide
      rw [hnu, hst, hbt, show 9 + 2 - 9 = 2 by decide]; exact hs
    · have hm : Frame.mk 15124009536 39609782854222681519645008 2 0 3 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 18121974096 (posStep (10 - 1)) = 15124009536 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4503110955536 43) (Nat.lor 18121974096 (Nat.shiftLeft (10 * 6 - 1) 36)) = 39609782854222681519645008 := by decide +kernel
      have hbt : bokType9 10 = 0 := by decide
      rw [hnu, hst, hbt, show 10 + 2 - 9 = 3 by decide]; exact hs
    · have hm : Frame.mk 31743771936 39609782854223093836505424 2 0 4 14 ∈ N9HomData6.frames := by rw [shard6_frames_eq]; simp
      have hs := shard6_sound _ hm
      have hnu : compose36 18121974096 (posStep (11 - 1)) = 31743771936 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4503110955536 43) (Nat.lor 18121974096 (Nat.shiftLeft (11 * 6 - 1) 36)) = 39609782854223093836505424 := by decide +kernel
      have hbt : bokType9 11 = 0 := by decide
      rw [hnu, hst, hbt, show 11 + 2 - 9 = 4 by decide]; exact hs
    · have hm : Frame.mk 5142701136 39609782854223506153365840 2 1 5 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 18121974096 (posStep (12 - 1)) = 5142701136 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4503110955536 43) (Nat.lor 18121974096 (Nat.shiftLeft (12 * 6 - 1) 36)) = 39609782854223506153365840 := by decide +kernel
      have hbt : bokType9 12 = 1 := by decide
      rw [hnu, hst, hbt, show 12 + 2 - 9 = 5 by decide]; exact hs
    · have hm : Frame.mk 36329042496 39609782854223918470226256 2 2 6 14 ∈ N9HomData5.frames := by rw [shard5_frames_eq]; simp
      have hs := shard5_sound _ hm
      have hnu : compose36 18121974096 (posStep (13 - 1)) = 36329042496 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4503110955536 43) (Nat.lor 18121974096 (Nat.shiftLeft (13 * 6 - 1) 36)) = 39609782854223918470226256 := by decide +kernel
      have hbt : bokType9 13 = 2 := by decide
      rw [hnu, hst, hbt, show 13 + 2 - 9 = 6 by decide]; exact hs
    · have hm : Frame.mk 26109048096 39609782854224330787086672 2 2 7 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 18121974096 (posStep (14 - 1)) = 26109048096 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4503110955536 43) (Nat.lor 18121974096 (Nat.shiftLeft (14 * 6 - 1) 36)) = 39609782854224330787086672 := by decide +kernel
      have hbt : bokType9 14 = 2 := by decide
      rw [hnu, hst, hbt, show 14 + 2 - 9 = 7 by decide]; exact hs
  · intro ell h1 h2 hnb
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  · intro ell h1 h2 hnb hnc hgt
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

private theorem d1_ell10_sound :
    TreeSound (compose36 idPerm36 (posStep 9))
      (Nat.lor (Nat.shiftLeft 0 43) (Nat.lor idPerm36 (Nat.shiftLeft (10 * 6 - 1) 36)))
      1 (bokType9 10) (10 + 0 - 9) 14 := by
  have hnu_eq : compose36 idPerm36 (posStep 9) = 31696561536 := by decide +kernel
  have hstk_eq : Nat.lor (Nat.shiftLeft 0 43) (Nat.lor idPerm36 (Nat.shiftLeft (10 * 6 - 1) 36)) = 4090794095120 := by decide +kernel
  have hlt_eq : bokType9 10 = 0 := by decide
  rw [hnu_eq, hstk_eq, hlt_eq, show 10 + 0 - 9 = 1 by decide]
  refine TreeSound.mk 14 6 (by decide) (fun h => by omega) ?_ ?_ ?_ ?_ ?_
  · intro hlt; omega
  · intro ell h1 h2 hnb
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
    · exact Or.inr (Or.inl ⟨by omega, by decide⟩)
  · intro ell h1 h2 hnb hpc hgt
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · have hm : Frame.mk 10005591936 35983005395378395253253504 2 0 1 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 31696561536 (posStep (9 - 1)) = 10005591936 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4090794095120 43) (Nat.lor 31696561536 (Nat.shiftLeft (9 * 6 - 1) 36)) = 35983005395378395253253504 := by decide +kernel
      have hbt : bokType9 9 = 0 := by decide
      rw [hnu, hst, hbt, show 9 + 1 - 9 = 1 by decide]; exact hs
    · have hm : Frame.mk 26175755376 35983005395378807570113920 2 0 2 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 31696561536 (posStep (10 - 1)) = 26175755376 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4090794095120 43) (Nat.lor 31696561536 (Nat.shiftLeft (10 * 6 - 1) 36)) = 35983005395378807570113920 := by decide +kernel
      have hbt : bokType9 10 = 0 := by decide
      rw [hnu, hst, hbt, show 10 + 1 - 9 = 2 by decide]; exact hs
    · have hm : Frame.mk 13544855616 35983005395379219886974336 2 0 3 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 31696561536 (posStep (11 - 1)) = 13544855616 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4090794095120 43) (Nat.lor 31696561536 (Nat.shiftLeft (11 * 6 - 1) 36)) = 35983005395379219886974336 := by decide +kernel
      have hbt : bokType9 11 = 0 := by decide
      rw [hnu, hst, hbt, show 11 + 1 - 9 = 3 by decide]; exact hs
    · have hm : Frame.mk 23153813376 35983005395379632203834752 2 1 4 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 31696561536 (posStep (12 - 1)) = 23153813376 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4090794095120 43) (Nat.lor 31696561536 (Nat.shiftLeft (12 * 6 - 1) 36)) = 35983005395379632203834752 := by decide +kernel
      have hbt : bokType9 12 = 1 := by decide
      rw [hnu, hst, hbt, show 12 + 1 - 9 = 4 by decide]; exact hs
    · have hm : Frame.mk 5236941936 35983005395380044520695168 2 2 5 14 ∈ N9HomData2.frames := by rw [shard2_frames_eq]; simp
      have hs := shard2_sound _ hm
      have hnu : compose36 31696561536 (posStep (13 - 1)) = 5236941936 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4090794095120 43) (Nat.lor 31696561536 (Nat.shiftLeft (13 * 6 - 1) 36)) = 35983005395380044520695168 := by decide +kernel
      have hbt : bokType9 13 = 2 := by decide
      rw [hnu, hst, hbt, show 13 + 1 - 9 = 5 by decide]; exact hs
    · have hm : Frame.mk 10055923776 35983005395380456837555584 2 2 6 14 ∈ N9HomData7.frames := by rw [shard7_frames_eq]; simp
      have hs := shard7_sound _ hm
      have hnu : compose36 31696561536 (posStep (14 - 1)) = 10055923776 := by decide +kernel
      have hst : Nat.lor (Nat.shiftLeft 4090794095120 43) (Nat.lor 31696561536 (Nat.shiftLeft (14 * 6 - 1) 36)) = 35983005395380456837555584 := by decide +kernel
      have hbt : bokType9 14 = 2 := by decide
      rw [hnu, hst, hbt, show 14 + 1 - 9 = 6 by decide]; exact hs
  · intro ell h1 h2 hnb
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  · intro ell h1 h2 hnb hnc hgt
    have hcases : ell = 1 ∨ ell = 2 ∨ ell = 3 ∨ ell = 4 ∨ ell = 5 ∨ ell = 6 ∨ ell = 7 ∨ ell = 8 ∨ ell = 9 ∨ ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega
    · omega

/-- **Exact `ROOT-H` Witness-Tree Soundness** (`759,697` pure-kernel verified nodes). -/
theorem rootH_tree_sound : TreeSound idPerm36 0 0 0 0 15 := by
  refine TreeSound.mk 15 6 (by decide) (fun h => by omega) (fun h => by omega) ?_ ?_ ?_ ?_
  · intro ell h1 h2 _; omega
  · intro ell h1 h2 _ _ hgt
    have hcases : ell = 10 ∨ ell = 11 ∨ ell = 12 ∨ ell = 13 ∨ ell = 14 ∨ ell = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact d1_ell10_sound
    · exact d1_ell11_sound
    · exact d1_ell12_sound
    · exact d1_ell13_sound
    · exact d1_ell14_sound
    · exact d1_ell15_sound
  · intro ell h1 h2 _; omega
  · intro ell h1 h2 _ _ hgt; omega

/-! ## 3. Exact Lift to `N9MacroSound` (`S_9` Left-Invariance + History Monotonicity) -/

/-- Push rows `0 .. lim - 1` generated by permutation `nu` onto history `H`. -/
def pushRows (nu : List Nat) (lim : Nat) (H : List RowKey9) : List RowKey9 :=
  (List.range lim).map (fun idx =>
    rowKey9 (compose9 nu (gPow9 (idx / 6))) (rowTmpl9.getD (idx % 6) [])) ++ H

/-- Exact `N9MacroSound` soundness predicate on a `(nu, H, lt, s, maxA)` macro-state. -/
inductive MacroTreeSound : List Nat → List RowKey9 → Nat → Nat → Nat → Prop where
  | mk {nu : List Nat} {H : List RowKey9} {lt s maxA : Nat} (ckLim cjLim : Nat) :
    cjLim ≤ 6 →
    (13 ≤ s → 6 * ckLim + cjLim ≤ 6 * (26 - s)) →
    (ckLim < maxA → cjLim < 6 ∧
      rowKey9 (compose9 nu (gPow9 ckLim)) (rowTmpl9.getD cjLim []) ∈ H) →
    (∀ ell, 1 ≤ ell → ell ≤ maxA → bokStep9 lt ell ≠ none →
      (ell + s ≤ 9) ∨
      ((ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 5 ≤ cjLim)) ∧ ell + s - 9 ≤ 17) ∨
      (¬(ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 5 ≤ cjLim)) ∧
        ((ell + s ≤ 27) ∨ (ell - 1 < ckLim) ∨ (ell - 1 = ckLim ∧ cjLim < 3) ∨ (ckLim < ell - 1)))) →
    (∀ ell, 1 ≤ ell → ell ≤ maxA → bokStep9 lt ell ≠ none →
      (ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 5 ≤ cjLim)) → 9 < ell + s →
      MacroTreeSound (compose9 nu (compose9 (gPow9 (ell - 1)) gh9))
        (pushRows nu (ell * 6 - 1) H) (bokType9 ell) (ell + s - 9) 14) →
    (∀ ell, 1 ≤ ell → ell ≤ maxA → bokStep9 lt ell ≠ none →
      (ell + s ≤ 18) ∨
      ((ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 4 ≤ cjLim)) ∧ ell + s - 18 ≤ 9) ∨
      (¬(ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 4 ≤ cjLim)) ∧
        ((ell + s ≤ 27) ∨ (ell - 1 < ckLim) ∨ (ell - 1 = ckLim ∧ cjLim < 3) ∨ (ckLim < ell - 1)))) →
    (∀ ell, 1 ≤ ell → ell ≤ maxA → bokStep9 lt ell ≠ none →
      (ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 4 ≤ cjLim)) → 18 < ell + s →
      MacroTreeSound (compose9 nu (compose9 (gPow9 (ell - 1)) gh29))
        (pushRows nu (ell * 6 - 2) H) 0 (ell + s - 18) 15) →
    MacroTreeSound nu H lt s maxA

private theorem gPow9_isPerm9 : ∀ k, isPerm9 (gPow9 k) = true
  | 0 => by decide
  | k + 1 => compose9_isPerm9 (gPow9_isPerm9 k) generators_are_perms.1

private theorem rowTmpl9_isPerm9 (j : Nat) (hj : j < 6) : isPerm9 (rowTmpl9.getD j []) = true := by
  have hall := rowTmpl9_all_perms
  rw [List.all_eq_true] at hall
  have hmem : rowTmpl9.getD j [] ∈ rowTmpl9 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rowTmpl9_count]; exact hj)]
    exact List.getElem_mem _
  exact hall _ hmem

private theorem mem_pushRows_old {nu : List Nat} {lim : Nat} {H : List RowKey9} {rk : RowKey9}
    (h : rk ∈ H) : rk ∈ pushRows nu lim H :=
  List.mem_append_right _ h

private theorem mem_pushRows_new {nu : List Nat} {lim idx : Nat} {H : List RowKey9}
    (hidx : idx < lim) :
    rowKey9 (compose9 nu (gPow9 (idx / 6))) (rowTmpl9.getD (idx % 6) []) ∈ pushRows nu lim H :=
  List.mem_append_left _ (List.mem_map.mpr ⟨idx, List.mem_range.mpr hidx, rfl⟩)

private theorem isPerm9_get_lt {p : List Nat} (hp : isPerm9 p = true) :
    ∀ x ∈ p, x < 9 := by
  intro x hx
  obtain ⟨i, hi, hix⟩ := List.getElem_of_mem hx
  have hlen := isPerm9_length hp
  have := isPerm9_getD_lt_9 hp i (by omega)
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] at this
  simpa [hix] using this

private theorem compose9_id_left {p : List Nat} (hp : isPerm9 p = true) :
    compose9 [0, 1, 2, 3, 4, 5, 6, 7, 8] p = p := by
  unfold compose9
  have hid : ∀ x, x < 9 → ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat).getD x 0 = x := by
    intro x hx
    match x with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 => rfl
    | n + 9 => omega
  have hmap : p.map (fun x => ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat).getD x 0) = p.map id :=
    List.map_congr_left (fun x hx => hid x (isPerm9_get_lt hp x hx))
  rw [hmap, List.map_id]

private theorem lor_36_eq_add {nu lim : Nat} (hnu : nu < 2 ^ 36) :
    Nat.lor nu (Nat.shiftLeft lim 36) = nu + lim * 2 ^ 36 := by
  change nu ||| lim <<< 36 = _
  rw [Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_or]
  by_cases hb : b < 36
  · rw [Nat.testBit_mul_two_pow]; simp [show ¬(36 ≤ b) by omega]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hd : (nu + lim * 2 ^ 36) / 2 ^ b = nu / 2 ^ b + lim * 2 ^ (36 - b) := by
      have hk : 2 ^ 36 = 2 ^ (36 - b) * 2 ^ b := by rw [← Nat.pow_add]; congr 1; omega
      rw [hk, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos b)]
    have hev : lim * 2 ^ (36 - b) = 2 * (lim * 2 ^ (36 - b - 1)) := by
      have ⟨m, hm⟩ : ∃ m, 36 - b = m + 1 := ⟨36 - b - 1, by omega⟩
      rw [hm, Nat.pow_succ, show m + 1 - 1 = m by omega, Nat.mul_comm (2 ^ m) 2, ← Nat.mul_assoc, Nat.mul_comm lim 2, Nat.mul_assoc]
    rw [hd, hev, Nat.add_comm, Nat.mul_add_mod]
  · have hn : nu.testBit b = false :=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hnu (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [hn, Bool.false_or, Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hp : 2 ^ b = 2 ^ 36 * 2 ^ (b - 36) := by rw [← Nat.pow_add]; congr 1; omega
    rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_right _ _ (Nat.two_pow_pos 36), Nat.div_eq_of_lt hnu,
        Nat.zero_add, Nat.mul_div_cancel _ (Nat.two_pow_pos 36)]

/-- **Master Left-Invariance + History-Monotonicity Lift**:
any `TreeSound` node lifts to `MacroTreeSound` under ANY left-multiplication `nu0 ∈ S_9`
and ANY superset history `H` containing the `nu0`-image of the ancestor stack! -/
theorem treeSound_implies_macroTreeSound {nu stk depth lt s maxA : Nat}
    (hts : TreeSound nu stk depth lt s maxA) :
    ∀ {nu0 : List Nat} {H : List RowKey9},
      isPerm9 nu0 = true →
      isPerm9 (unpack9 nu) = true →
      nu < 2 ^ 36 →
      StkInv stk depth →
      maxA ≤ 15 →
      (∀ i < depth,
        let e := stkEntry stk i
        ∀ idx < Nat.shiftRight e 36,
          rowKey9 (compose9 nu0 (compose9 (unpack9 (Nat.land e 0xfffffffff)) (gPow9 (idx / 6))))
            (rowTmpl9.getD (idx % 6) []) ∈ H) →
      MacroTreeSound (compose9 nu0 (unpack9 nu)) H lt s maxA := by
  induction hts with
  | @mk nu stk depth lt s maxA ckLim cjLim hcj_le hq3 hcoll hpos_arith hpos_rec hneg_arith hneg_rec ihp ihn =>
    intro nu0 H hnu0 hnu hnu_lt hstk hmaxA hH
    have hlift_stk :
        ∀ {nuLim : Nat} (hlim : nuLim ≤ 89) (H' : List RowKey9),
          (∀ rk ∈ H, rk ∈ H') →
          (∀ idx < nuLim, rowKey9 (compose9 (compose9 nu0 (unpack9 nu)) (gPow9 (idx / 6)))
            (rowTmpl9.getD (idx % 6) []) ∈ H') →
          ∀ i < depth + 1,
            let e := stkEntry (Nat.lor (Nat.shiftLeft stk 43) (Nat.lor nu (Nat.shiftLeft nuLim 36))) i
            ∀ idx < Nat.shiftRight e 36,
              rowKey9 (compose9 nu0 (compose9 (unpack9 (Nat.land e 0xfffffffff)) (gPow9 (idx / 6))))
                (rowTmpl9.getD (idx % 6) []) ∈ H' := by
      intro nuLim hlim H' hHold hHnew i hi
      cases i with
      | zero =>
        have h0 := stkEntry_push_zero stk nu nuLim hnu_lt (by omega)
        have hlo : Nat.land (Nat.lor nu (Nat.shiftLeft nuLim 36)) 0xfffffffff = nu := by
          rw [lor_36_eq_add hnu_lt]
          change (nu + nuLim * 2 ^ 36) &&& (2 ^ 36 - 1) = nu
          rw [Nat.and_two_pow_sub_one_eq_mod, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hnu_lt]
        have hhi : Nat.shiftRight (Nat.lor nu (Nat.shiftLeft nuLim 36)) 36 = nuLim := by
          rw [lor_36_eq_add hnu_lt]
          change (nu + nuLim * 2 ^ 36) >>> 36 = nuLim
          rw [Nat.shiftRight_eq_div_pow, Nat.add_mul_div_right _ _ (Nat.two_pow_pos 36),
              Nat.div_eq_of_lt hnu_lt, Nat.zero_add]
        dsimp only
        rw [h0, hlo, hhi]
        intro idx hidx
        have hassoc : compose9 (compose9 nu0 (unpack9 nu)) (gPow9 (idx / 6)) =
            compose9 nu0 (compose9 (unpack9 nu) (gPow9 (idx / 6))) :=
          compose9_assoc (fun x hx => by
            rw [isPerm9_length hnu]; exact isPerm9_get_lt (gPow9_isPerm9 (idx / 6)) x hx)
        rw [← hassoc]
        exact hHnew idx hidx
      | succ j =>
        dsimp only
        rw [stkEntry_push_succ stk nu nuLim j hnu_lt (by omega)]
        intro idx hidx
        exact hHold _ (hH j (Nat.lt_of_succ_lt_succ hi) idx hidx)
    refine MacroTreeSound.mk ckLim cjLim hcj_le hq3 ?_ hpos_arith ?_ hneg_arith ?_
    · intro hck
      obtain ⟨hcj, i, hi, idx, hidx, heq⟩ := hcoll hck
      refine ⟨hcj, ?_⟩
      have ⟨hanc_p, _⟩ := hstk i hi
      have hassoc : compose9 (compose9 nu0 (unpack9 nu)) (gPow9 ckLim) =
          compose9 nu0 (compose9 (unpack9 nu) (gPow9 ckLim)) :=
        compose9_assoc (fun x hx => by
          rw [isPerm9_length hnu]; exact isPerm9_get_lt (gPow9_isPerm9 ckLim) x hx)
      rw [hassoc]
      have hleft := rowKey9_left_inv hnu0
        (compose9_isPerm9 hanc_p (gPow9_isPerm9 (idx / 6)))
        (compose9_isPerm9 hnu (gPow9_isPerm9 ckLim))
        (rowTmpl9_isPerm9 (idx % 6) (Nat.mod_lt _ (by decide)))
        (rowTmpl9_isPerm9 cjLim hcj)
        heq
      rw [← hleft]
      exact hH i hi idx hidx
    · intro ell h1 h2 hnb hpc hgt
      have he1 : ell - 1 < 15 := by omega
      have ⟨hup, hpp, hplt⟩ := compose36_isPerm9 hnu (posStep_isPerm9 ⟨ell - 1, he1⟩)
      have hlim : ell * 6 - 1 ≤ 89 := by omega
      have hsub := ihp ell h1 h2 hnb hpc hgt hnu0 hpp hplt
        (stkInv_push hstk hnu hnu_lt hlim) (by decide)
        (hlift_stk hlim (pushRows (compose9 nu0 (unpack9 nu)) (ell * 6 - 1) H)
          (fun _ m => mem_pushRows_old m) (fun _ hi => mem_pushRows_new hi))
      have hnu_eq : compose9 nu0 (unpack9 (compose36 nu (posStep (ell - 1)))) =
          compose9 (compose9 nu0 (unpack9 nu)) (compose9 (gPow9 (ell - 1)) gh9) := by
        rw [hup, posStep_eq_macro ⟨ell - 1, he1⟩]
        exact (compose9_assoc (fun x hx => by
          rw [isPerm9_length hnu]
          exact isPerm9_get_lt (compose9_isPerm9 (gPow9_isPerm9 _) generators_are_perms.2.2.1) x hx)).symm
      rwa [hnu_eq] at hsub
    · intro ell h1 h2 hnb hnc hgt
      have he1 : ell - 1 < 15 := by omega
      have ⟨hun, hnp, hnlt⟩ := compose36_isPerm9 hnu (negStep_isPerm9 ⟨ell - 1, he1⟩)
      have hlim : ell * 6 - 2 ≤ 89 := by omega
      have hsub := ihn ell h1 h2 hnb hnc hgt hnu0 hnp hnlt
        (stkInv_push hstk hnu hnu_lt hlim) (Nat.le_refl 15)
        (hlift_stk hlim (pushRows (compose9 nu0 (unpack9 nu)) (ell * 6 - 2) H)
          (fun _ m => mem_pushRows_old m) (fun _ hi => mem_pushRows_new hi))
      have hnu_eq : compose9 nu0 (unpack9 (compose36 nu (negStep (ell - 1)))) =
          compose9 (compose9 nu0 (unpack9 nu)) (compose9 (gPow9 (ell - 1)) gh29) := by
        rw [hun, negStep_eq_macro ⟨ell - 1, he1⟩]
        exact (compose9_assoc (fun x hx => by
          rw [isPerm9_length hnu]
          exact isPerm9_get_lt (compose9_isPerm9 (gPow9_isPerm9 _) generators_are_perms.2.2.2.1) x hx)).symm
      rwa [hnu_eq] at hsub

private theorem macroTreeSound_mono_H {nu : List Nat} {H H' : List RowKey9} {lt s maxA : Nat}
    (h : MacroTreeSound nu H lt s maxA) (hsubH : ∀ rk ∈ H, rk ∈ H') :
    MacroTreeSound nu H' lt s maxA := by
  induction h generalizing H' with
  | mk ckLim cjLim hcj_le hq3 hcoll hpos_arith hpos_rec hneg_arith hneg_rec ihp ihn =>
    exact MacroTreeSound.mk ckLim cjLim hcj_le hq3
      (fun hlt => let ⟨hcj, hm⟩ := hcoll hlt; ⟨hcj, hsubH _ hm⟩)
      hpos_arith
      (fun ell h1 h2 hnb hpc hgt => ihp ell h1 h2 hnb hpc hgt (fun rk mrk => by
        rw [pushRows, List.mem_append] at mrk ⊢; exact mrk.imp id (hsubH rk)))
      hneg_arith
      (fun ell h1 h2 hnb hnc hgt => ihn ell h1 h2 hnb hnc hgt (fun rk mrk => by
        rw [pushRows, List.mem_append] at mrk ⊢; exact mrk.imp id (hsubH rk)))

/-- **History & `(lt, maxA)` monotonicity**: adding rows to `H`, banning transitions (`lt = 0 → lt'`),
or lowering `maxA` (`15 → 14`) preserves `MacroTreeSound` unconditionally. -/
theorem macroTreeSound_mono {nu : List Nat} {H H' : List RowKey9} {lt' s maxA' : Nat}
    (h : MacroTreeSound nu H 0 s 15)
    (hsubH : ∀ rk ∈ H, rk ∈ H')
    (hmax : maxA' ≤ 15) :
    MacroTreeSound nu H' lt' s maxA' := by
  cases h with
  | mk ckLim cjLim hcj_le hq3 hcoll hpos_arith hpos_rec hneg_arith hneg_rec =>
    refine MacroTreeSound.mk ckLim cjLim hcj_le hq3 ?_ ?_ ?_ ?_ ?_
    · intro hlt
      have ⟨hcj, hm⟩ := hcoll (Nat.lt_of_lt_of_le hlt hmax)
      exact ⟨hcj, hsubH _ hm⟩
    · intro ell h1 h2 _
      exact hpos_arith ell h1 (Nat.le_trans h2 hmax) (by rw [bokStep9_from_zero]; simp)
    · intro ell h1 h2 _ hpc hgt
      have hchild := hpos_rec ell h1 (Nat.le_trans h2 hmax) (by rw [bokStep9_from_zero]; simp) hpc hgt
      exact macroTreeSound_mono_H hchild (fun rk mrk => by
        rw [pushRows, List.mem_append] at mrk ⊢; exact mrk.imp id (hsubH rk))
    · intro ell h1 h2 _
      exact hneg_arith ell h1 (Nat.le_trans h2 hmax) (by rw [bokStep9_from_zero]; simp)
    · intro ell h1 h2 _ hnc hgt
      have hchild := hneg_rec ell h1 (Nat.le_trans h2 hmax) (by rw [bokStep9_from_zero]; simp) hnc hgt
      exact macroTreeSound_mono_H hchild (fun rk mrk => by
        rw [pushRows, List.mem_append] at mrk ⊢; exact mrk.imp id (hsubH rk))

/-! ## 4. ALL 6 Roots (`H, C3, C2, I0, I1, I2`) Subsumed by `ROOT-H` -/

theorem rootH_macro_sound (H0 : List RowKey9) :
    MacroTreeSound [0, 1, 2, 3, 4, 5, 6, 7, 8] H0 0 0 15 := by
  have h := treeSound_implies_macroTreeSound rootH_tree_sound
    (nu0 := [0, 1, 2, 3, 4, 5, 6, 7, 8]) (H := H0)
    (by decide) idPerm36_isPerm9 idPerm36_lt
    (fun i hi => absurd hi (Nat.not_lt_zero i)) (Nat.le_refl 15)
    (fun i hi => absurd hi (Nat.not_lt_zero i))
  rwa [compose9_id_left idPerm36_isPerm9, idPerm36_unpack] at h

theorem rootC3_macro_sound (H0 : List RowKey9) :
    MacroTreeSound gh39 H0 0 0 15 := by
  have h := treeSound_implies_macroTreeSound rootH_tree_sound
    (nu0 := gh39) (H := H0)
    generators_are_perms.2.2.2.2 idPerm36_isPerm9 idPerm36_lt
    (fun i hi => absurd hi (Nat.not_lt_zero i)) (Nat.le_refl 15)
    (fun i hi => absurd hi (Nat.not_lt_zero i))
  have hid : compose9 gh39 (unpack9 idPerm36) = gh39 := by decide +kernel
  rwa [hid] at h

theorem rootC2_macro_sound (H0 : List RowKey9) :
    MacroTreeSound gh29 H0 0 0 15 := by
  have h := treeSound_implies_macroTreeSound rootH_tree_sound
    (nu0 := gh29) (H := H0)
    generators_are_perms.2.2.2.1 idPerm36_isPerm9 idPerm36_lt
    (fun i hi => absurd hi (Nat.not_lt_zero i)) (Nat.le_refl 15)
    (fun i hi => absurd hi (Nat.not_lt_zero i))
  have hid : compose9 gh29 (unpack9 idPerm36) = gh29 := by decide +kernel
  rwa [hid] at h

theorem rootI0_macro_sound (H0 : List RowKey9) :
    MacroTreeSound [0, 1, 2, 3, 4, 5, 6, 7, 8] H0 0 0 14 :=
  macroTreeSound_mono (rootH_macro_sound H0) (fun _ m => m) (by decide)

theorem rootI1_macro_sound (H0 : List RowKey9) :
    MacroTreeSound [0, 1, 2, 3, 4, 5, 6, 7, 8] H0 1 0 14 :=
  macroTreeSound_mono (rootH_macro_sound H0) (fun _ m => m) (by decide)

theorem rootI2_macro_sound (H0 : List RowKey9) :
    MacroTreeSound [0, 1, 2, 3, 4, 5, 6, 7, 8] H0 2 0 14 :=
  macroTreeSound_mono (rootH_macro_sound H0) (fun _ m => m) (by decide)

theorem all_6_roots_sound (H0 : List RowKey9) :
    MacroTreeSound [0, 1, 2, 3, 4, 5, 6, 7, 8] H0 0 0 15 ∧
    MacroTreeSound gh39 H0 0 0 15 ∧
    MacroTreeSound gh29 H0 0 0 15 ∧
    MacroTreeSound [0, 1, 2, 3, 4, 5, 6, 7, 8] H0 0 0 14 ∧
    MacroTreeSound [0, 1, 2, 3, 4, 5, 6, 7, 8] H0 1 0 14 ∧
    MacroTreeSound [0, 1, 2, 3, 4, 5, 6, 7, 8] H0 2 0 14 :=
  ⟨rootH_macro_sound H0, rootC3_macro_sound H0, rootC2_macro_sound H0,
   rootI0_macro_sound H0, rootI1_macro_sound H0, rootI2_macro_sound H0⟩

/-! ## 5. Exact Macro-Walk Dual Bound & `Almanac.LowerBoundAt 9 408470` Bridge -/

inductive MacroStep where
  | pos (ell : Nat)
  | neg (ell : Nat)
  | trunc3 (ell : Nat)
  | trunc4 (ell : Nat)
  | auxT2H
  | auxT3H
  | auxT4_15
  | auxT5

def MacroStep.cost : MacroStep → Int
  | .pos ell | .neg ell | .trunc3 ell | .trunc4 ell => 2 * (ell : Int)
  | .auxT2H | .auxT3H => 0
  | .auxT4_15 | .auxT5 => 30

def MacroStep.cov : MacroStep → Int
  | .pos ell => 46 * (ell : Int) - 8
  | .neg ell => 46 * (ell : Int) - 16
  | .trunc3 ell => 46 * (ell : Int) - 24
  | .trunc4 ell => 46 * (ell : Int) - 32
  | .auxT2H | .auxT3H => -8
  | .auxT4_15 => 658
  | .auxT5 => 650

def macroWalkCost (steps : List MacroStep) : Int :=
  steps.foldl (fun acc st => acc + st.cost) 0

def macroWalkCov (steps : List MacroStep) : Int :=
  steps.foldl (fun acc st => acc + st.cov) 0

private theorem foldl_add_shift {α : Type} (f : α → Int) (xs : List α) (a : Int) :
    xs.foldl (fun acc x => acc + f x) a = a + xs.foldl (fun acc x => acc + f x) 0 := by
  induction xs generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rw [ih (a + f x), ih (0 + f x)]
    omega

inductive ValidMacroWalk : Nat → Nat → List MacroStep → Prop where
  | nil (s : Nat) (hs : s ≤ 17) : ValidMacroWalk s s []
  | step {s s' sEnd : Nat} {st : MacroStep} {rest : List MacroStep}
      (hs : s ≤ 17) (hs' : s' ≤ 17)
      (hdual : 203 * st.cost - 9 * st.cov + 8 * (17 - (s : Int)) - 8 * (17 - (s' : Int)) ≥ 0)
      (hrest : ValidMacroWalk s' sEnd rest) :
      ValidMacroWalk s sEnd (st :: rest)

theorem validMacroWalk_slack {s sEnd : Nat} {steps : List MacroStep}
    (hw : ValidMacroWalk s sEnd steps) :
    203 * macroWalkCost steps - 9 * macroWalkCov steps +
      8 * (17 - (s : Int)) - 8 * (17 - (sEnd : Int)) ≥ 0 := by
  induction hw with
  | nil s _ => unfold macroWalkCost macroWalkCov; simp
  | @step s s' sEnd st rest _ _ hdual _ ih =>
    unfold macroWalkCost macroWalkCov at ih ⊢
    simp only [List.foldl_cons]
    rw [foldl_add_shift MacroStep.cost rest (0 + st.cost),
        foldl_add_shift MacroStep.cov rest (0 + st.cov)]
    omega

private theorem validMacroWalk_end_le {s sEnd : Nat} {steps : List MacroStep}
    (hw : ValidMacroWalk s sEnd steps) : sEnd ≤ 17 := by
  induction hw with
  | nil _ hs => exact hs
  | step _ _ _ _ ih => exact ih

theorem n9_macro_walk_dual_bound {sEnd : Nat} {steps : List MacroStep}
    (hw : ValidMacroWalk 0 sEnd steps) :
    203 * macroWalkCost steps - 9 * macroWalkCov steps ≥ -136 := by
  have h := validMacroWalk_slack hw
  have hend : sEnd ≤ 17 := validMacroWalk_end_le hw
  omega

theorem macro_step_dual_pos_reset {s ell : Nat} (h : ell + s ≤ 9) :
    203 * (MacroStep.pos ell).cost - 9 * (MacroStep.pos ell).cov +
      8 * (17 - (s : Int)) - 8 * (17 - (0 : Int)) ≥ 0 := by
  dsimp only [MacroStep.cost, MacroStep.cov]; omega

theorem macro_step_dual_pos_step {s ell : Nat} (h : 9 ≤ ell + s) :
    203 * (MacroStep.pos ell).cost - 9 * (MacroStep.pos ell).cov +
      8 * (17 - (s : Int)) - 8 * (17 - ((ell + s - 9 : Nat) : Int)) ≥ 0 := by
  dsimp only [MacroStep.cost, MacroStep.cov]; omega

theorem macro_step_dual_neg_reset {s ell : Nat} (h : ell + s ≤ 18) :
    203 * (MacroStep.neg ell).cost - 9 * (MacroStep.neg ell).cov +
      8 * (17 - (s : Int)) - 8 * (17 - (0 : Int)) ≥ 0 := by
  dsimp only [MacroStep.cost, MacroStep.cov]; omega

theorem macro_step_dual_neg_step {s ell : Nat} (h : 18 ≤ ell + s) :
    203 * (MacroStep.neg ell).cost - 9 * (MacroStep.neg ell).cov +
      8 * (17 - (s : Int)) - 8 * (17 - ((ell + s - 18 : Nat) : Int)) ≥ 0 := by
  dsimp only [MacroStep.cost, MacroStep.cov]; omega

theorem macro_step_dual_trunc3 {s ell : Nat} (h : ell + s ≤ 27) :
    203 * (MacroStep.trunc3 ell).cost - 9 * (MacroStep.trunc3 ell).cov +
      8 * (17 - (s : Int)) - 8 * (17 - (0 : Int)) ≥ 0 := by
  dsimp only [MacroStep.cost, MacroStep.cov]; omega

theorem macro_step_dual_trunc4 {s ell : Nat} (hs : s ≤ 17) (hell : ell ≤ 15) :
    203 * (MacroStep.trunc4 ell).cost - 9 * (MacroStep.trunc4 ell).cov +
      8 * (17 - (s : Int)) - 8 * (17 - (0 : Int)) ≥ 0 := by
  dsimp only [MacroStep.cost, MacroStep.cov]; omega

theorem macro_step_dual_auxT2H {s : Nat} (h : s ≤ 9) :
    203 * MacroStep.auxT2H.cost - 9 * MacroStep.auxT2H.cov +
      8 * (17 - (s : Int)) - 8 * (17 - (0 : Int)) ≥ 0 := by
  dsimp only [MacroStep.cost, MacroStep.cov]; omega

theorem macro_step_dual_auxT3H {s : Nat} (h : s ≤ 9) :
    203 * MacroStep.auxT3H.cost - 9 * MacroStep.auxT3H.cov +
      8 * (17 - (s : Int)) - 8 * (17 - (0 : Int)) ≥ 0 := by
  dsimp only [MacroStep.cost, MacroStep.cov]; omega

theorem macro_step_dual_auxT4_15 {s : Nat} (hs : s ≤ 17) :
    203 * MacroStep.auxT4_15.cost - 9 * MacroStep.auxT4_15.cov +
      8 * (17 - (s : Int)) - 8 * (17 - (0 : Int)) ≥ 0 := by
  dsimp only [MacroStep.cost, MacroStep.cov]; omega

theorem macro_step_dual_auxT5 {s : Nat} (hs : s ≤ 17) :
    203 * MacroStep.auxT5.cost - 9 * MacroStep.auxT5.cov +
      8 * (17 - (s : Int)) - 8 * (17 - (0 : Int)) ≥ 0 := by
  dsimp only [MacroStep.cost, MacroStep.cov]; omega

theorem lower_nine_408470_of_n9_macro_embed
    (hEmbed : ∀ w : Almanac.Word 9, Almanac.IsSuperpermutation 9 w →
      ∃ sEnd : Nat, ∃ steps : List MacroStep,
        ValidMacroWalk 0 sEnd steps ∧
        macroWalkCov steps = 8 * 5032 ∧
        macroWalkCost steps ≤ (w.length : Int) - 408246) :
    Almanac.LowerBoundAt 9 408470 := by
  intro w hw
  obtain ⟨sEnd, steps, hwalk, hcov, hcost⟩ := hEmbed w hw
  have hdual := n9_macro_walk_dual_bound hwalk
  rw [hcov] at hdual
  change (408470 : Nat) ≤ w.length
  omega

end Superperm.SmallN.N9HomSound

#print axioms Superperm.SmallN.N9HomSound.rootH_tree_sound
#print axioms Superperm.SmallN.N9HomSound.all_6_roots_sound
#print axioms Superperm.SmallN.N9HomSound.n9_macro_walk_dual_bound
#print axioms Superperm.SmallN.N9HomSound.lower_nine_408470_of_n9_macro_embed

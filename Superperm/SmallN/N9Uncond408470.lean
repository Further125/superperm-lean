import Superperm.SmallN.N9HomSound
import Superperm.SmallN.N9ModelBridge

/-!
# Unconditional Pure-Kernel Proof of `Almanac.LowerBoundAt 9 408470`

Connects the pure-kernel `759,697`-node `ROOT-H` witness-tree homomorphism
certificate (`Superperm.SmallN.N9HomSound.rootH_tree_sound`) directly to the
symbolic `IsModelChain 9` → `SandwichedCapacity` macro-walk bridge
(`Superperm.SmallN.N9ModelBridge.lower_nine_408470_of_sound_n9_dfa`) via an
18-state `SoundN9DFA` (`numStates = 18`, `d = id`, `rootH = 17`), proving:

```lean
theorem lower_nine_408470 : Almanac.LowerBoundAt 9 408470
```

with `0 sorry`, `0 admit`, `0 native_decide`, zero custom axioms
(`⊆ {propext, Classical.choice, Quot.sound}`), and **zero dependency on
`N9CertData0..15`**.
-/

namespace Superperm.SmallN.N9Uncond408470

open Superperm.SmallN.N9DualCert
open Superperm.SmallN.N9MacroSound
open Superperm.SmallN.N9HomCore
open Superperm.SmallN.N9HomSound
open Superperm.SmallN.N9ModelBridge

/-! ## 1. Exact Correspondence Between `N9HomCore` and `N9ModelBridge` -/

private theorem gPow9_eq_powG9 (k : Nat) : gPow9 k = powG9 k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [gPow9, powG9, ih]

private theorem gPow9_isPerm9' (k : Nat) : isPerm9 (gPow9 k) = true := by
  induction k with
  | zero => decide
  | succ k ih => exact compose9_isPerm9 ih generators_are_perms.1

private theorem rowTmpl9_isPerm9' (j : Nat) (hj : j < 6) : isPerm9 (rowTmpl9.getD j []) = true := by
  have hall := rowTmpl9_all_perms
  rw [List.all_eq_true] at hall
  have hmem : rowTmpl9.getD j [] ∈ rowTmpl9 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [rowTmpl9_count]; exact hj)]
    exact List.getElem_mem _
  exact hall _ hmem

private theorem compose9_id_right' {p : List Nat} (hp : isPerm9 p = true) :
    compose9 p [0, 1, 2, 3, 4, 5, 6, 7, 8] = p := by
  have hlen := N9HomCore.isPerm9_length hp
  apply List.ext_getElem
  · simp [compose9, hlen]
  · intro i h1 h2
    have hi : i < 9 := by omega
    have hmap : (compose9 p [0, 1, 2, 3, 4, 5, 6, 7, 8])[i]'h1 =
        p.getD i 0 := by
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8)
        with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hmap, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
    rfl

private theorem compose9_id_left' {p : List Nat} (hp : isPerm9 p = true) :
    compose9 [0, 1, 2, 3, 4, 5, 6, 7, 8] p = p := by
  apply List.ext_getElem
  · simp [compose9]
  · intro i h1 h2
    have hmap : (compose9 [0, 1, 2, 3, 4, 5, 6, 7, 8] p)[i]'h1 =
        ([0, 1, 2, 3, 4, 5, 6, 7, 8] : List Nat).getD (p[i]'h2) 0 := by
      simp [compose9]
    rw [hmap]
    have hlt := isPerm9_mem_lt hp (List.getElem_mem h2)
    rcases (by omega : p[i] = 0 ∨ p[i] = 1 ∨ p[i] = 2 ∨ p[i] = 3 ∨ p[i] = 4 ∨ p[i] = 5 ∨ p[i] = 6 ∨ p[i] = 7 ∨ p[i] = 8)
      with heq | heq | heq | heq | heq | heq | heq | heq | heq <;> simp [heq]

private theorem compose9_g9_gPow9 (k : Nat) : compose9 g9 (gPow9 k) = gPow9 (k + 1) := by
  induction k with
  | zero => exact compose9_id_right' generators_are_perms.1
  | succ k ih =>
    change compose9 g9 (compose9 (gPow9 k) g9) = compose9 (compose9 (gPow9 k) g9) g9
    rw [← compose9_assoc (fun x hx => by
      rw [N9HomCore.isPerm9_length (gPow9_isPerm9' k)]
      exact isPerm9_mem_lt generators_are_perms.1 hx), ih]
    rfl

private theorem argMinAux_lt (xs : List Nat) (bestIdx bestVal idx : Nat) (h : bestIdx < idx) :
    argMinAux bestIdx bestVal idx xs < idx + xs.length := by
  induction xs generalizing bestIdx bestVal idx with
  | nil => simpa [argMinAux] using h
  | cons x xs ih =>
    simp only [argMinAux, List.length_cons]
    split
    · have := ih idx x (idx + 1) (by omega); omega
    · have := ih bestIdx bestVal (idx + 1) (by omega); omega

private theorem argMin_lt {l : List Nat} (hne : l ≠ []) : argMin l < l.length := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    simp only [argMin, List.length_cons]
    have := argMinAux_lt xs 0 x 1 (by omega)
    omega

private theorem isRotated_rotPrefix {l : List Nat} (ix : Nat) (hix : ix < l.length) :
    l ~r rotPrefix l ix := by
  refine ⟨ix, ?_⟩
  unfold rotPrefix
  rw [List.rotate_eq_drop_append_take_mod, Nat.mod_eq_of_lt hix]

private theorem rowEquiv_refl' (r : Nat × List Nat) : rowEquiv r r :=
  ⟨rfl, List.IsRotated.refl _⟩

private theorem rowEquiv_symm' {r1 r2 : Nat × List Nat} (h : rowEquiv r1 r2) : rowEquiv r2 r1 :=
  ⟨h.1.symm, h.2.symm⟩

private theorem rowEquiv_trans' {r1 r2 r3 : Nat × List Nat}
    (h1 : rowEquiv r1 r2) (h2 : rowEquiv r2 r3) : rowEquiv r1 r3 :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

private theorem rowEquiv_of_rowKey9_eq {nu1 nu2 : List Nat} {j1 j2 : Nat}
    (hj1 : j1 < 6) (hj2 : j2 < 6)
    (heq : rowKey9 nu1 (rowTmpl9.getD j1 []) = rowKey9 nu2 (rowTmpl9.getD j2 [])) :
    rowEquiv (rawRow9 nu1 j1) (rawRow9 nu2 j2) := by
  unfold rowKey9 at heq
  simp only [Prod.mk.injEq] at heq
  have hl1 : ((compose9 nu1 (rowTmpl9.getD j1 [])).take 8).length = 8 := by
    rw [List.length_take, cellRows9_length nu1 j1 hj1]; decide
  have hl2 : ((compose9 nu2 (rowTmpl9.getD j2 [])).take 8).length = 8 := by
    rw [List.length_take, cellRows9_length nu2 j2 hj2]; decide
  have h1 := isRotated_rotPrefix (argMin ((compose9 nu1 (rowTmpl9.getD j1 [])).take 8))
    (argMin_lt (List.ne_nil_of_length_pos (by omega)))
  have h2 := isRotated_rotPrefix (argMin ((compose9 nu2 (rowTmpl9.getD j2 [])).take 8))
    (argMin_lt (List.ne_nil_of_length_pos (by omega)))
  rw [heq.2] at h1
  exact ⟨heq.1, h1.trans h2.symm⟩

/-! ## 2. `tokenRows` ↔ `pushRows` Correspondence -/

private theorem tokenRowsAux_snd_eq (nu : List Nat) (ell endC : Nat)
    (hnu : isPerm9 nu = true) (hell : 1 ≤ ell) :
    (tokenRowsAux nu ell endC).2 =
      compose9 nu (compose9 (gPow9 (ell - 1))
        (if endC = 1 then gh9 else if endC = 2 then gh29 else gh39)) := by
  induction ell generalizing nu with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [tokenRowsAux, Nat.add_sub_cancel, gPow9]
      have hid : compose9 [0, 1, 2, 3, 4, 5, 6, 7, 8]
          (if endC = 1 then gh9 else if endC = 2 then gh29 else gh39) =
          (if endC = 1 then gh9 else if endC = 2 then gh29 else gh39) := by
        split_ifs <;> decide
      rw [hid]
    | succ m' =>
      change (tokenRowsAux (compose9 nu g9) (m' + 1) endC).2 = _
      rw [ih (compose9 nu g9) (compose9_isPerm9 hnu generators_are_perms.1) (by omega)]
      have hg_perm := generators_are_perms.1
      have hgm_perm := gPow9_isPerm9' m'
      have hm_perm : isPerm9 (if endC = 1 then gh9 else if endC = 2 then gh29 else gh39) = true := by
        split_ifs
        · exact generators_are_perms.2.2.1
        · exact generators_are_perms.2.2.2.1
        · exact generators_are_perms.2.2.2.2
      simp only [Nat.add_sub_cancel]
      have h1 := N9HomCore.compose9_assoc (a := nu) (b := g9)
        (c := compose9 (gPow9 m') (if endC = 1 then gh9 else if endC = 2 then gh29 else gh39))
        (fun x hx => by
          rw [N9HomCore.isPerm9_length hg_perm]
          exact isPerm9_mem_lt (compose9_isPerm9 hgm_perm hm_perm) hx)
      have h2 := N9HomCore.compose9_assoc (a := g9) (b := gPow9 m')
        (c := (if endC = 1 then gh9 else if endC = 2 then gh29 else gh39))
        (fun x hx => by
          rw [N9HomCore.isPerm9_length hgm_perm]
          exact isPerm9_mem_lt hm_perm hx)
      rw [h1, ← h2, compose9_g9_gPow9]

private theorem tokenRowsAux_mem (nu : List Nat) (ell endC idx : Nat)
    (hnu : isPerm9 nu = true) (hell : 1 ≤ ell) (hend : endC ≤ 5) (hidx : idx < ell * 6 - endC) :
    rawRow9 (compose9 nu (gPow9 (idx / 6))) (idx % 6) ∈ (tokenRowsAux nu ell endC).1 := by
  induction ell generalizing nu idx with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [tokenRowsAux, cellRows9, List.mem_map, List.mem_range]
      have hd : idx / 6 = 0 := by omega
      have hm : idx % 6 = idx := by omega
      refine ⟨idx, by omega, ?_⟩
      rw [hd, hm, gPow9, compose9_id_right' hnu]
    | succ m' =>
      change rawRow9 (compose9 nu (gPow9 (idx / 6))) (idx % 6) ∈
        cellRows9 nu 6 ++ (tokenRowsAux (compose9 nu g9) (m' + 1) endC).1
      rw [List.mem_append]
      by_cases h6 : idx < 6
      · left
        simp only [cellRows9, List.mem_map, List.mem_range]
        refine ⟨idx, h6, ?_⟩
        rw [Nat.div_eq_of_lt h6, Nat.mod_eq_of_lt h6, gPow9, compose9_id_right' hnu]
      · right
        have hsub := ih (compose9 nu g9) (idx - 6)
          (compose9_isPerm9 hnu generators_are_perms.1) (by omega) (by omega)
        have hdiv : (idx - 6) / 6 + 1 = idx / 6 := by omega
        have hmod : (idx - 6) % 6 = idx % 6 := by omega
        rw [compose9_assoc (fun x hx => by
              rw [N9HomCore.isPerm9_length generators_are_perms.1]
              exact isPerm9_mem_lt (gPow9_isPerm9' ((idx - 6) / 6)) hx),
            compose9_g9_gPow9, hdiv, hmod] at hsub
        exact hsub

private theorem rawRow9_mem_tokenRows_of_idx {nu : List Nat} {ell endC k j : Nat}
    (hnu : isPerm9 nu = true) (hell : 1 ≤ ell) (hend : endC ≤ 5) (hj : j < 6)
    (hlt : k * 6 + j < ell * 6 - endC) :
    rawRow9 (compose9 nu (gPow9 k)) j ∈ (tokenRows nu ell endC).1 := by
  have hm := tokenRowsAux_mem nu ell endC (k * 6 + j) hnu hell hend hlt
  have hd : (k * 6 + j) / 6 = k := by omega
  have hmod : (k * 6 + j) % 6 = j := by omega
  rw [hd, hmod] at hm
  exact hm

/-! ## 3. Exact `pos → 15` and `bokStep9 = none` Collision Certificates -/

private theorem rowEq36_pos_forb_lt12 :
    ∀ e : Fin 11,
      rowEq36 (compose36 idPerm36 (rtGPow (6 * e.val)))
              (compose36 (posStep e.val) (rtGPow 85)) 3 = true := by
  decide +kernel

private theorem rowEq36_pos_forb_12 :
    rowEq36 (compose36 idPerm36 (rtGPow 0))
            (compose36 (posStep 11) (rtGPow 71)) 0 = true := by
  decide +kernel

private theorem rowEq36_pos_forb_ge13 :
    ∀ e : Fin 3,
      rowEq36 (compose36 idPerm36 (rtGPow (6 * e.val + 1)))
              (compose36 (posStep (e.val + 12)) (rtGPow 66)) 1 = true := by
  decide +kernel

private theorem pos_forb_rowKey_eq {nuP : List Nat} {ell1 j1 j2 rh : Nat}
    (hnuP : isPerm9 nuP = true) (h1 : 1 ≤ ell1) (h15 : ell1 ≤ 15)
    (hj1 : j1 < 90) (hj2 : j2 < 90) (hrh : rh < 4)
    (hchk : rowEq36 (compose36 idPerm36 (rtGPow j1))
                    (compose36 (posStep (ell1 - 1)) (rtGPow j2)) rh = true) :
    rowKey9 (compose9 nuP (gPow9 (j1 / 6))) (rowTmpl9.getD (j1 % 6) []) =
      rowKey9 (compose9 (compose9 nuP (compose9 (gPow9 (ell1 - 1)) gh9)) (gPow9 (j2 / 6)))
        (rowTmpl9.getD (j2 % 6) []) := by
  have hpstep := posStep_isPerm9 ⟨ell1 - 1, by omega⟩
  have hbase := rowEq36_sound idPerm36_isPerm9 hpstep hj1 hj2 hrh hchk
  rw [idPerm36_unpack, gPow9,
      compose9_id_left' (gPow9_isPerm9' _),
      posStep_eq_macro ⟨ell1 - 1, by omega⟩] at hbase
  have hstep_perm := compose9_isPerm9 (gPow9_isPerm9' (ell1 - 1)) generators_are_perms.2.2.1
  have hleft := rowKey9_left_inv hnuP
    (gPow9_isPerm9' (j1 / 6))
    (compose9_isPerm9 hstep_perm (gPow9_isPerm9' (j2 / 6)))
    (rowTmpl9_isPerm9' (j1 % 6) (Nat.mod_lt _ (by decide)))
    (rowTmpl9_isPerm9' (j2 % 6) (Nat.mod_lt _ (by decide)))
    hbase
  have hassoc : compose9 nuP (compose9 (compose9 (gPow9 (ell1 - 1)) gh9) (gPow9 (j2 / 6))) =
      compose9 (compose9 nuP (compose9 (gPow9 (ell1 - 1)) gh9)) (gPow9 (j2 / 6)) :=
    (compose9_assoc (fun x hx => by
      rw [N9HomCore.isPerm9_length hstep_perm]
      exact isPerm9_mem_lt (gPow9_isPerm9' (j2 / 6)) hx)).symm
  rwa [hassoc] at hleft

/-! ## 4. Collision-Free History Invariant & `SoundN9DFA` Instance -/

/-- Every `RowKey9` in `H` is represented by an equivalent row in `used`. -/
private def KeyInUsed (used : List (Nat × List Nat)) (rk : RowKey9) : Prop :=
  ∃ (nu : List Nat) (j : Nat), isPerm9 nu = true ∧ j < 6 ∧
    rk = rowKey9 nu (rowTmpl9.getD j []) ∧
    ∃ r ∈ used, rowEquiv r (rawRow9 nu j)

private theorem keyInUsed_mono {used used' : List (Nat × List Nat)} {rk : RowKey9}
    (h : KeyInUsed used rk) (hsub : ∀ r ∈ used, r ∈ used') : KeyInUsed used' rk := by
  obtain ⟨nu, j, hnu, hj, heq, r, hr, hre⟩ := h
  exact ⟨nu, j, hnu, hj, heq, r, hsub r hr, hre⟩

private theorem keyInUsed_pushRows {used : List (Nat × List Nat)} {nu : List Nat}
    {ell endC lim : Nat} {H : List RowKey9}
    (hnu : isPerm9 nu = true) (hell : 1 ≤ ell) (hend : endC ≤ 5) (hlim : lim ≤ ell * 6 - endC)
    (hH : ∀ rk ∈ H, KeyInUsed used rk) :
    ∀ rk ∈ pushRows nu lim H, KeyInUsed (used ++ (tokenRows nu ell endC).1) rk := by
  intro rk hrk
  rw [pushRows, List.mem_append] at hrk
  rcases hrk with hnew | hold
  · rw [List.mem_map] at hnew
    obtain ⟨idx, hidx, rfl⟩ := hnew
    rw [List.mem_range] at hidx
    refine ⟨compose9 nu (gPow9 (idx / 6)), idx % 6,
      compose9_isPerm9 hnu (gPow9_isPerm9' _), Nat.mod_lt _ (by decide), rfl,
      rawRow9 (compose9 nu (gPow9 (idx / 6))) (idx % 6),
      List.mem_append_right _ (tokenRowsAux_mem nu ell endC idx hnu hell hend (by omega)),
      rowEquiv_refl' _⟩
  · exact keyInUsed_mono (hH rk hold) (fun _ m => List.mem_append_left _ m)

private theorem not_rowsFree_of_keyInUsed {used newRows : List (Nat × List Nat)}
    {nu : List Nat} {k j : Nat}
    (hj : j < 6)
    (hmem : rawRow9 (compose9 nu (gPow9 k)) j ∈ newRows)
    (hkey : KeyInUsed used (rowKey9 (compose9 nu (gPow9 k)) (rowTmpl9.getD j []))) :
    ¬ RowsFree used newRows := by
  intro hrf
  obtain ⟨nu0, j0, _, hj0, heq, r, hr, hre⟩ := hkey
  have hre' := rowEquiv_of_rowKey9_eq hj hj0 heq
  exact hrf.2 r hr _ hmem (rowEquiv_trans' hre (rowEquiv_symm' hre'))

private theorem keyInUsed_of_eq {used : List (Nat × List Nat)} {nuP : List Nat}
    {j1 j2 : Nat} {nu : List Nat}
    (hkey1 : KeyInUsed used (rowKey9 (compose9 nuP (gPow9 (j1 / 6))) (rowTmpl9.getD (j1 % 6) [])))
    (heq : rowKey9 (compose9 nuP (gPow9 (j1 / 6))) (rowTmpl9.getD (j1 % 6) []) =
           rowKey9 (compose9 nu (gPow9 (j2 / 6))) (rowTmpl9.getD (j2 % 6) [])) :
    KeyInUsed used (rowKey9 (compose9 nu (gPow9 (j2 / 6))) (rowTmpl9.getD (j2 % 6) [])) := by
  obtain ⟨nu0, j0, hnu0, hj0, h1, r, hr, hre⟩ := hkey1
  exact ⟨nu0, j0, hnu0, hj0, heq.symm.trans h1, r, hr, hre⟩

/-! ## 5. The 18-State Dual-Certified `SoundN9DFA` (`d u = u`, `rootH = 17`) -/

private def macroTrans (u a : Nat) : Nat :=
  if a < 15 then
    let ell := a + 1
    if ell + (17 - u) ≤ 9 then 17
    else if ell + (17 - u) ≤ 26 then u + 9 - ell
    else if ell + (17 - u) = 27 then 0xfffe
    else 0xffff
  else
    let ell := a - 14
    if ell + (17 - u) ≤ 18 then 17
    else if ell + (17 - u) ≤ 27 then u + 18 - ell
    else 0xffff

private theorem macroTrans_dual (u a : Nat) (hu : u < 18) (ha : a < 30) :
    codeValidAt 18 id u a (macroTrans u a) := by
  unfold codeValidAt macroTrans symEll
  by_cases ha15 : a < 15
  · simp only [ha15, ↓reduceIte]
    by_cases h1 : a + 1 + (17 - u) ≤ 9
    · simp only [h1, ↓reduceIte]; change 17 < 18 ∧ 17 + (a + 1) ≤ u + 9 * 1; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : a + 1 + (17 - u) ≤ 26
      · simp only [h2, ↓reduceIte]
        have hne1 : u + 9 - (a + 1) ≠ 0xffff := by omega
        have hne2 : u + 9 - (a + 1) ≠ 0xfffe := by omega
        have hne3 : u + 9 - (a + 1) ≠ 0xfffd := by omega
        simp only [hne1, hne2, hne3, ↓reduceIte]
        change u + 9 - (a + 1) < 18 ∧ u + 9 - (a + 1) + (a + 1) ≤ u + 9 * 1; omega
      · simp only [h2, ↓reduceIte]
        by_cases h3 : a + 1 + (17 - u) = 27
        · simp only [h3, ↓reduceIte]; change a + 1 ≤ u + 10; omega
        · simp only [h3, ↓reduceIte]
  · simp only [ha15, ↓reduceIte]
    by_cases h1 : a - 14 + (17 - u) ≤ 18
    · simp only [h1, ↓reduceIte]; change 17 < 18 ∧ 17 + (a - 14) ≤ u + 9 * 2; omega
    · simp only [h1, ↓reduceIte]
      by_cases h2 : a - 14 + (17 - u) ≤ 27
      · simp only [h2, ↓reduceIte]
        have hne1 : u + 18 - (a - 14) ≠ 0xffff := by omega
        have hne2 : u + 18 - (a - 14) ≠ 0xfffe := by omega
        have hne3 : u + 18 - (a - 14) ≠ 0xfffd := by omega
        simp only [hne1, hne2, hne3, ↓reduceIte]
        change u + 18 - (a - 14) < 18 ∧ u + 18 - (a - 14) + (a - 14) ≤ u + 9 * 2; omega
      · simp only [h2, ↓reduceIte]

private theorem macroTreeSound_root_any (nu : List Nat) (hnu : isPerm9 nu = true) :
    MacroTreeSound nu [] 0 0 15 := by
  have h := treeSound_implies_macroTreeSound rootH_tree_sound
    (nu0 := nu) (H := []) hnu idPerm36_isPerm9 idPerm36_lt
    (fun i hi => absurd hi (Nat.not_lt_zero i)) (Nat.le_refl 15)
    (fun i hi => absurd hi (Nat.not_lt_zero i))
  have hid : compose9 nu (unpack9 idPerm36) = nu := by
    rw [idPerm36_unpack, gPow9]
    exact compose9_id_right' hnu
  rwa [hid] at h

private theorem pos_forbidden_kill {nu : List Nat} {used : List (Nat × List Nat)}
    {ell1 ell endC : Nat} {nuP : List Nat}
    (hnu : isPerm9 nu = true) (hnuP : isPerm9 nuP = true)
    (h1 : 1 ≤ ell1) (h15 : ell1 ≤ 15)
    (hell1 : 1 ≤ ell) (hend : endC ≤ 3)
    (husedP : ∀ idx < 6 * ell1 - 1,
      KeyInUsed used (rowKey9 (compose9 nuP (gPow9 (idx / 6))) (rowTmpl9.getD (idx % 6) [])))
    (hnu_eq : nu = compose9 nuP (compose9 (gPow9 (ell1 - 1)) gh9))
    (hrf : RowsFree used (tokenRows nu ell endC).1)
    (hcase : (ell1 ≤ 11 ∧ ell = 15) ∨ (ell1 = 12 ∧ 13 ≤ ell) ∨ ((ell1 = 13 ∨ ell1 = 14 ∨ ell1 = 15) ∧ 12 ≤ ell)) :
    False := by
  rcases hcase with ⟨hle11, rfl⟩ | ⟨rfl, h13⟩ | ⟨h1345, h12⟩
  · have hchk := rowEq36_pos_forb_lt12 ⟨ell1 - 1, by omega⟩
    have heq := pos_forb_rowKey_eq hnuP h1 h15 (by omega) (by omega) (by omega) hchk
    rw [← hnu_eq] at heq
    have hkey := keyInUsed_of_eq (husedP (6 * (ell1 - 1)) (by omega)) heq
    exact not_rowsFree_of_keyInUsed (Nat.mod_lt _ (by decide))
      (tokenRowsAux_mem nu 15 endC 85 hnu (by omega) (by omega) (by omega)) hkey hrf
  · have heq := pos_forb_rowKey_eq hnuP (ell1 := 12) (j1 := 0) (j2 := 71) (rh := 0)
      (by omega) (by omega) (by omega) (by omega) (by omega) rowEq36_pos_forb_12
    rw [← hnu_eq] at heq
    have hkey := keyInUsed_of_eq (husedP 0 (by omega)) heq
    exact not_rowsFree_of_keyInUsed (Nat.mod_lt _ (by decide))
      (tokenRowsAux_mem nu ell endC 71 hnu hell1 (by omega) (by omega)) hkey hrf
  · rcases h1345 with rfl | rfl | rfl
    · have hchk := rowEq36_pos_forb_ge13 ⟨0, by omega⟩
      have heq := pos_forb_rowKey_eq hnuP (ell1 := 13) (j1 := 1) (j2 := 66) (rh := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) hchk
      rw [← hnu_eq] at heq
      have hkey := keyInUsed_of_eq (husedP 1 (by omega)) heq
      exact not_rowsFree_of_keyInUsed (Nat.mod_lt _ (by decide))
        (tokenRowsAux_mem nu ell endC 66 hnu hell1 (by omega) (by omega)) hkey hrf
    · have hchk := rowEq36_pos_forb_ge13 ⟨1, by omega⟩
      have heq := pos_forb_rowKey_eq hnuP (ell1 := 14) (j1 := 7) (j2 := 66) (rh := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) hchk
      rw [← hnu_eq] at heq
      have hkey := keyInUsed_of_eq (husedP 7 (by omega)) heq
      exact not_rowsFree_of_keyInUsed (Nat.mod_lt _ (by decide))
        (tokenRowsAux_mem nu ell endC 66 hnu hell1 (by omega) (by omega)) hkey hrf
    · have hchk := rowEq36_pos_forb_ge13 ⟨2, by omega⟩
      have heq := pos_forb_rowKey_eq hnuP (ell1 := 15) (j1 := 13) (j2 := 66) (rh := 1)
        (by omega) (by omega) (by omega) (by omega) (by omega) hchk
      rw [← hnu_eq] at heq
      have hkey := keyInUsed_of_eq (husedP 13 (by omega)) heq
      exact not_rowsFree_of_keyInUsed (Nat.mod_lt _ (by decide))
        (tokenRowsAux_mem nu ell endC 66 hnu hell1 (by omega) (by omega)) hkey hrf

private def macroInv (u : Nat) (nu : List Nat) (used : List (Nat × List Nat)) : Prop :=
  u < 18 ∧
  ∃ (H : List RowKey9) (lt maxA : Nat),
    lt ≤ 2 ∧ 14 ≤ maxA ∧
    MacroTreeSound nu H lt (17 - u) maxA ∧
    (∀ rk ∈ H, KeyInUsed used rk) ∧
    (lt = 1 → ∃ nuP, isPerm9 nuP = true ∧
      (∀ idx < 71, KeyInUsed used (rowKey9 (compose9 nuP (gPow9 (idx / 6))) (rowTmpl9.getD (idx % 6) []))) ∧
      nu = compose9 nuP (compose9 (gPow9 11) gh9)) ∧
    (lt = 2 → ∃ nuP ell1, isPerm9 nuP = true ∧ (ell1 = 13 ∨ ell1 = 14 ∨ ell1 = 15) ∧
      (∀ idx < 6 * ell1 - 1, KeyInUsed used (rowKey9 (compose9 nuP (gPow9 (idx / 6))) (rowTmpl9.getD (idx % 6) []))) ∧
      nu = compose9 nuP (compose9 (gPow9 (ell1 - 1)) gh9)) ∧
    (maxA = 14 → ∃ nuP ell1, isPerm9 nuP = true ∧ 1 ≤ ell1 ∧ ell1 ≤ 15 ∧
      (∀ idx < 6 * ell1 - 1, KeyInUsed used (rowKey9 (compose9 nuP (gPow9 (idx / 6))) (rowTmpl9.getD (idx % 6) []))) ∧
      nu = compose9 nuP (compose9 (gPow9 (ell1 - 1)) gh9))

private theorem pos_allowed_of_inv {nu : List Nat} {used : List (Nat × List Nat)}
    {lt maxA ell endC : Nat}
    (hnu : isPerm9 nu = true) (hlt_le2 : lt ≤ 2) (hmax14 : 14 ≤ maxA)
    (hell1 : 1 ≤ ell) (hell15 : ell ≤ 15) (hend : endC ≤ 3)
    (hlt1 : lt = 1 → ∃ nuP, isPerm9 nuP = true ∧
      (∀ idx < 71, KeyInUsed used (rowKey9 (compose9 nuP (gPow9 (idx / 6))) (rowTmpl9.getD (idx % 6) []))) ∧
      nu = compose9 nuP (compose9 (gPow9 11) gh9))
    (hlt2 : lt = 2 → ∃ nuP ell1, isPerm9 nuP = true ∧ (ell1 = 13 ∨ ell1 = 14 ∨ ell1 = 15) ∧
      (∀ idx < 6 * ell1 - 1, KeyInUsed used (rowKey9 (compose9 nuP (gPow9 (idx / 6))) (rowTmpl9.getD (idx % 6) []))) ∧
      nu = compose9 nuP (compose9 (gPow9 (ell1 - 1)) gh9))
    (hmaxA : maxA = 14 → ∃ nuP ell1, isPerm9 nuP = true ∧ 1 ≤ ell1 ∧ ell1 ≤ 15 ∧
      (∀ idx < 6 * ell1 - 1, KeyInUsed used (rowKey9 (compose9 nuP (gPow9 (idx / 6))) (rowTmpl9.getD (idx % 6) []))) ∧
      nu = compose9 nuP (compose9 (gPow9 (ell1 - 1)) gh9))
    (hrf : RowsFree used (tokenRows nu ell endC).1) :
    ell ≤ maxA ∧ bokStep9 lt ell ≠ none := by
  constructor
  · by_contra hgt
    have h14 : maxA = 14 := by omega
    have h15 : ell = 15 := by omega
    obtain ⟨nuP, ell1, hnuP, he1, he15, husedP, hnu_eq⟩ := hmaxA h14
    by_cases h11 : ell1 ≤ 11
    · exact pos_forbidden_kill hnu hnuP he1 he15 hell1 hend husedP hnu_eq hrf (Or.inl ⟨h11, h15⟩)
    · by_cases h12 : ell1 = 12
      · subst h12
        exact pos_forbidden_kill hnu hnuP (by omega) (by omega) hell1 hend husedP hnu_eq hrf
          (Or.inr (Or.inl ⟨rfl, by omega⟩))
      · exact pos_forbidden_kill hnu hnuP he1 he15 hell1 hend husedP hnu_eq hrf
          (Or.inr (Or.inr ⟨by omega, by omega⟩))
  · intro hnone
    rw [bokStep9_none_iff] at hnone
    rcases hnone with ⟨hlt1_ge, h13⟩ | ⟨hlt2_eq, h12⟩
    · rcases (by omega : lt = 1 ∨ lt = 2) with rfl | rfl
      · obtain ⟨nuP, hnuP, husedP, hnu_eq⟩ := hlt1 rfl
        exact pos_forbidden_kill hnu hnuP (ell1 := 12) (by omega) (by omega) hell1 hend husedP hnu_eq hrf
          (Or.inr (Or.inl ⟨rfl, by omega⟩))
      · obtain ⟨nuP, ell1, hnuP, h134, husedP, hnu_eq⟩ := hlt2 rfl
        exact pos_forbidden_kill hnu hnuP (by rcases h134 with rfl | rfl | rfl <;> omega)
          (by rcases h134 with rfl | rfl | rfl <;> omega) hell1 hend husedP hnu_eq hrf
          (Or.inr (Or.inr ⟨h134, by omega⟩))
    · obtain ⟨nuP, ell1, hnuP, h134, husedP, hnu_eq⟩ := hlt2 hlt2_eq
      exact pos_forbidden_kill hnu hnuP (by rcases h134 with rfl | rfl | rfl <;> omega)
        (by rcases h134 with rfl | rfl | rfl <;> omega) hell1 hend husedP hnu_eq hrf
        (Or.inr (Or.inr ⟨h134, h12⟩))

/-- Plug-and-play `SoundN9DFA` built directly from `N9HomSound.rootH_tree_sound`
(`759,697` pure-kernel verified nodes, ZERO dependency on `N9CertData0..15`). -/
private def macroDFA : SoundN9DFA where
  numStates := 18
  d := id
  rootH := 17
  hrootH_lt := by decide
  hrootH_d := rfl
  hMax := fun _ hu => by dsimp only [id]; omega
  trans := macroTrans
  hDual := macroTrans_dual
  inv := macroInv
  hInv_rootH nu hnu :=
    ⟨by decide, [], 0, 15, by decide, by decide, macroTreeSound_root_any nu hnu,
     fun _ h => by simp at h, fun h => by omega, fun h => by omega, fun h => by omega⟩
  hStep u nu used ell isNeg hu hnu hinv hell1 hell15 hrf := by
    obtain ⟨_, H, lt, maxA, hlt_le2, hmax14, htree, hH, hlt1, hlt2, hmaxA⟩ := hinv
    cases htree with
    | mk ckLim cjLim hcj_le hq3 hcoll hpos_arith hpos_rec hneg_arith hneg_rec =>
      have hforb : ell ≤ maxA ∧ bokStep9 lt ell ≠ none :=
        pos_allowed_of_inv hnu hlt_le2 hmax14 hell1 hell15
          (by cases isNeg <;> simp) hlt1 hlt2 hmaxA hrf
      cases isNeg
      · simp only [Bool.false_eq_true, ↓reduceIte] at hrf ⊢
        have hpc : ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 5 ≤ cjLim) := by
          by_contra hnot
          have hck_lt : ckLim < maxA := by omega
          obtain ⟨hcj6, hmemH⟩ := hcoll hck_lt
          have hlt_idx : ckLim * 6 + cjLim < ell * 6 - 1 := by omega
          exact not_rowsFree_of_keyInUsed hcj6
            (rawRow9_mem_tokenRows_of_idx hnu hell1 (by omega) hcj6 hlt_idx)
            (hH _ hmemH) hrf
        have hle26 : ell + (17 - u) ≤ 26 := by
          rcases hpos_arith ell hell1 hforb.1 hforb.2 with h9 | ⟨_, h17⟩ | ⟨hn, _⟩
          · omega
          · omega
          · exact absurd hpc hn
        have hnnu_eq : (tokenRows nu ell 1).2 = compose9 nu (compose9 (gPow9 (ell - 1)) gh9) := by
          simpa [tokenRows] using tokenRowsAux_snd_eq nu ell 1 hnu hell1
        have hnnu_p : isPerm9 (tokenRows nu ell 1).2 = true := by
          rw [hnnu_eq]
          exact compose9_isPerm9 hnu (compose9_isPerm9 (gPow9_isPerm9' _) generators_are_perms.2.2.1)
        by_cases h9 : ell + (17 - u) ≤ 9
        · have htr : macroTrans u (ell - 1) = 17 := by
            unfold macroTrans; simp [show ell - 1 < 15 by omega, show ell - 1 + 1 = ell by omega, h9]
          rw [htr]
          refine ⟨by decide, by decide, by decide, by decide, [], fun _ h => by simp at h,
            by decide, [], 0, 15, by decide, by decide, macroTreeSound_root_any _ hnnu_p,
            fun _ h => by simp at h, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · have htr : macroTrans u (ell - 1) = u + 9 - ell := by
            unfold macroTrans
            simp [show ell - 1 < 15 by omega, show ell - 1 + 1 = ell by omega, h9, hle26]
          rw [htr]
          have hs_eq : 17 - (u + 9 - ell) = ell + (17 - u) - 9 := by omega
          refine ⟨by omega, by omega, by omega, by omega,
            used ++ (tokenRows nu ell 1).1, fun _ m => m, ?_⟩
          refine ⟨by omega, pushRows nu (ell * 6 - 1) H, bokType9 ell, 14,
            bokStep9_type_le_two ell, by decide, ?_,
            keyInUsed_pushRows hnu hell1 (by omega) (by omega) hH, ?_, ?_, ?_⟩
          · rw [hs_eq]
            change MacroTreeSound (tokenRows nu ell 1).2 (pushRows nu (ell * 6 - 1) H)
              (bokType9 ell) (ell + (17 - u) - 9) 14
            rw [hnnu_eq]
            exact hpos_rec ell hell1 hforb.1 hforb.2 hpc (by omega)
          · intro hbt
            have he12 : ell = 12 := by unfold bokType9 n9LoB at hbt; split_ifs at hbt <;> omega
            subst he12
            exact ⟨nu, hnu, fun idx hidx =>
              ⟨compose9 nu (gPow9 (idx / 6)), idx % 6,
                compose9_isPerm9 hnu (gPow9_isPerm9' _), Nat.mod_lt _ (by decide), rfl,
                rawRow9 (compose9 nu (gPow9 (idx / 6))) (idx % 6),
                List.mem_append_right _ (tokenRowsAux_mem nu 12 1 idx hnu (by omega) (by omega) (by omega)),
                rowEquiv_refl' _⟩, hnnu_eq⟩
          · intro hbt
            have he134 : ell = 13 ∨ ell = 14 ∨ ell = 15 := by
              unfold bokType9 n9LoB at hbt; split_ifs at hbt <;> omega
            exact ⟨nu, ell, hnu, he134, fun idx hidx =>
              ⟨compose9 nu (gPow9 (idx / 6)), idx % 6,
                compose9_isPerm9 hnu (gPow9_isPerm9' _), Nat.mod_lt _ (by decide), rfl,
                rawRow9 (compose9 nu (gPow9 (idx / 6))) (idx % 6),
                List.mem_append_right _ (tokenRowsAux_mem nu ell 1 idx hnu hell1 (by omega) (by omega)),
                rowEquiv_refl' _⟩, hnnu_eq⟩
          · intro _
            exact ⟨nu, ell, hnu, hell1, hell15, fun idx hidx =>
              ⟨compose9 nu (gPow9 (idx / 6)), idx % 6,
                compose9_isPerm9 hnu (gPow9_isPerm9' _), Nat.mod_lt _ (by decide), rfl,
                rawRow9 (compose9 nu (gPow9 (idx / 6))) (idx % 6),
                List.mem_append_right _ (tokenRowsAux_mem nu ell 1 idx hnu hell1 (by omega) (by omega)),
                rowEquiv_refl' _⟩, hnnu_eq⟩
      · simp only [↓reduceIte] at hrf ⊢
        have hnc : ell - 1 < ckLim ∨ (ell - 1 = ckLim ∧ 4 ≤ cjLim) := by
          by_contra hnot
          have hck_lt : ckLim < maxA := by omega
          obtain ⟨hcj6, hmemH⟩ := hcoll hck_lt
          have hlt_idx : ckLim * 6 + cjLim < ell * 6 - 2 := by omega
          exact not_rowsFree_of_keyInUsed hcj6
            (rawRow9_mem_tokenRows_of_idx hnu hell1 (by omega) hcj6 hlt_idx)
            (hH _ hmemH) hrf
        have hle27 : ell + (17 - u) ≤ 27 := by
          rcases hneg_arith ell hell1 hforb.1 hforb.2 with h18 | ⟨_, h9⟩ | ⟨hn, _⟩
          · omega
          · omega
          · exact absurd hnc hn
        have hnnu_eq : (tokenRows nu ell 2).2 = compose9 nu (compose9 (gPow9 (ell - 1)) gh29) := by
          simpa [tokenRows] using tokenRowsAux_snd_eq nu ell 2 hnu hell1
        have hnnu_p : isPerm9 (tokenRows nu ell 2).2 = true := by
          rw [hnnu_eq]
          exact compose9_isPerm9 hnu (compose9_isPerm9 (gPow9_isPerm9' _) generators_are_perms.2.2.2.1)
        by_cases h18 : ell + (17 - u) ≤ 18
        · have htr : macroTrans u (14 + ell) = 17 := by
            unfold macroTrans
            simp [show ¬(14 + ell < 15) by omega, show 14 + ell - 14 = ell by omega, h18]
          rw [htr]
          refine ⟨by decide, by decide, by decide, by decide, [], fun _ h => by simp at h,
            by decide, [], 0, 15, by decide, by decide, macroTreeSound_root_any _ hnnu_p,
            fun _ h => by simp at h, fun h => by omega, fun h => by omega, fun h => by omega⟩
        · have htr : macroTrans u (14 + ell) = u + 18 - ell := by
            unfold macroTrans
            simp [show ¬(14 + ell < 15) by omega, show 14 + ell - 14 = ell by omega, h18, hle27]
          rw [htr]
          have hs_eq : 17 - (u + 18 - ell) = ell + (17 - u) - 18 := by omega
          refine ⟨by omega, by omega, by omega, by omega,
            used ++ (tokenRows nu ell 2).1, fun _ m => m, ?_⟩
          refine ⟨by omega, pushRows nu (ell * 6 - 2) H, 0, 15, by decide, by decide, ?_,
            keyInUsed_pushRows hnu hell1 (by omega) (by omega) hH,
            fun h => by omega, fun h => by omega, fun h => by omega⟩
          rw [hs_eq]
          change MacroTreeSound (tokenRows nu ell 2).2 (pushRows nu (ell * 6 - 2) H)
            0 (ell + (17 - u) - 18) 15
          rw [hnnu_eq]
          exact hneg_rec ell hell1 hforb.1 hforb.2 hnc (by omega)
  hStep3 u nu used ell hu hnu hinv hell1 hell15 hrf := by
    obtain ⟨_, H, lt, maxA, hlt_le2, hmax14, htree, hH, hlt1, hlt2, hmaxA⟩ := hinv
    cases htree with
    | mk ckLim cjLim hcj_le hq3 hcoll hpos_arith hpos_rec hneg_arith hneg_rec =>
      have hforb : ell ≤ maxA ∧ bokStep9 lt ell ≠ none :=
        pos_allowed_of_inv hnu hlt_le2 hmax14 hell1 hell15 (by omega) hlt1 hlt2 hmaxA hrf
      have hle27 : ell + (17 - u) ≤ 27 := by
        rcases hpos_arith ell hell1 hforb.1 hforb.2 with h9 | ⟨_, h17⟩ | ⟨hn, hdisj⟩
        · omega
        · omega
        · rcases hdisj with h27 | hlt_c | ⟨heq_c, hcj3⟩ | hgt_c
          · exact h27
          · exact absurd (Or.inl hlt_c) hn
          · obtain ⟨hcj6, hmemH⟩ := hcoll (by omega)
            have hlt_idx : ckLim * 6 + cjLim < ell * 6 - 3 := by omega
            exact False.elim (not_rowsFree_of_keyInUsed hcj6
              (rawRow9_mem_tokenRows_of_idx hnu hell1 (by omega) hcj6 hlt_idx)
              (hH _ hmemH) hrf)
          · obtain ⟨hcj6, hmemH⟩ := hcoll (by omega)
            have hlt_idx : ckLim * 6 + cjLim < ell * 6 - 3 := by omega
            exact False.elim (not_rowsFree_of_keyInUsed hcj6
              (rawRow9_mem_tokenRows_of_idx hnu hell1 (by omega) hcj6 hlt_idx)
              (hH _ hmemH) hrf)
      unfold macroTrans
      simp only [show ell - 1 < 15 by omega, ↓reduceIte, show ell - 1 + 1 = ell by omega]
      split_ifs <;> omega
  hStepQ3 u nu used t hu hnu hinv ht9 ht13 hrf := by
    obtain ⟨_, H, lt, maxA, _, hmax14, htree, hH, _, _, _⟩ := hinv
    cases htree with
    | mk ckLim cjLim hcj_le hq3 hcoll _ _ _ _ =>
      dsimp only [id]
      by_cases hu5 : 5 ≤ u
      · omega
      · by_contra hgt
        have hs13 : 13 ≤ 17 - u := by omega
        have hlim := hq3 hs13
        have hle_t : ckLim * 6 + cjLim ≤ t * 6 := by omega
        have hck_lt : ckLim < maxA := by omega
        obtain ⟨hcj6, hmemH⟩ := hcoll hck_lt
        have hmem_new : rawRow9 (compose9 nu (gPow9 ckLim)) cjLim ∈
            (tokenRows nu t 0).1 ++ [rawRow9 (compose9 nu (powG9 t)) 0] := by
          rw [List.mem_append]
          by_cases hlt_t : ckLim * 6 + cjLim < t * 6
          · left
            exact rawRow9_mem_tokenRows_of_idx hnu (by omega) (by omega) hcj6 (by omega)
          · right
            have hck_t : ckLim = t := by omega
            have hcj_0 : cjLim = 0 := by omega
            rw [hck_t, hcj_0, gPow9_eq_powG9]
            simp
        exact not_rowsFree_of_keyInUsed hcj6 hmem_new (hH _ hmemH) hrf

/-- **Unconditional Pure-Kernel Lower Bound `S(9) ≥ 408,470`!** -/
theorem lower_nine_408470 : Almanac.LowerBoundAt 9 408470 :=
  lower_nine_408470_of_sound_n9_dfa macroDFA

end Superperm.SmallN.N9Uncond408470

import LowerBounds.SModel
import Superperm.SmallN.N8Line1Enc
import Superperm.SmallN.N8Line1Top
/-!
# Unconditional Pure-Kernel Soundness of `n = 8` Line 1 + Tight-Zone Bound
Connects `N8Line1Enc` (24-bit encoding & collision lemmas) with the pure-kernel
certificates in `N8Line1Local`, `N8Line1Dict`, `N8Line1Match`, `N8Line1LocalK0`,
`N8Line1LocalK1`, `N8Line1DfaDefs`, `N8Line1Dfa0`, `N8Line1Dfa1`, `N8Line1Core`,
and `N8Line1Top` to prove `n8_line1_zone_sound` unconditionally in pure core
Lean 4.35.0 (`0 sorry`, `0 admit`, `0 native_decide`, standard axioms only).
-/
set_option maxRecDepth 200000
set_option linter.unusedVariables false
namespace Superperm.SmallN.N8Line1Sound
open SuperpermLowerBounds
open SuperpermLowerBounds.S
open Superperm.SmallN.N8Line1Local
open Superperm.SmallN.N8Line1Dict
open Superperm.SmallN.N8Line1Match
open Superperm.SmallN.N8Line1LocalK0
open Superperm.SmallN.N8Line1LocalK1
open Superperm.SmallN.N8Line1DfaDefs
open Superperm.SmallN.N8Line1Dfa0
open Superperm.SmallN.N8Line1Dfa1
open Superperm.SmallN.N8Line1Core
open Superperm.SmallN.N8Line1Top
open Superperm.SmallN.N8Line1Enc
open Superperm.SmallN.N8Line1Local56
open Superperm.SmallN.N8Hit48Data0
open Superperm.SmallN.N8Hit48Data1
local macro "sel(" c:term ", " a:term ", " b:term ")" : term => `(@Bool.rec (fun _ => _) $b $a $c)
theorem ble_eq_false_of_lt {a b:ℕ} (h:b<a):Nat.ble a b=false:=by
  cases hb:Nat.ble a b with
  | false=>rfl
  | true=>exact absurd (Nat.le_of_ble_eq_true hb) (by omega)
theorem blt_eq_false_of_le {a b:ℕ} (h:b<=a):Nat.blt a b=false:=
  ble_eq_false_of_lt (by omega)
theorem blt_eq_true_of_lt {a b:ℕ} (h:a<b):Nat.blt a b=true:=
  Nat.ble_eq.mpr h
theorem beq_false_ne {a b:ℕ} (h:a≠b):Nat.beq a b=false:=by
  cases hb:Nat.beq a b with
  | false=>rfl
  | true=>exact absurd (Nat.eq_of_beq_eq_true hb) h
theorem ne_of_beq_false0 {a b:ℕ} (h:Nat.beq a b=false):a≠b:=by
  intro he;subst he;rw [Nat.beq_refl] at h;cases h
theorem land_pow_sub_one0 (x k:ℕ):Nat.land x (2^k - 1)=x%2^k:=
  Nat.and_two_pow_sub_one_eq_mod x k
theorem shiftRight_eq_div0 (x k:ℕ):Nat.shiftRight x k=x / 2^k:=
  Nat.shiftRight_eq_div_pow x k
theorem shiftLeft_eq_mul0 (x k:ℕ):Nat.shiftLeft x k=x*2^k:=
  Nat.shiftLeft_eq x k
theorem bit_test_ne_zero {m k:ℕ} :
    Nat.land m (Nat.shiftLeft 1 k)≠0<->m.testBit k=true:=by
  constructor
  · intro h
    by_contra hf
    have hfalse:m.testBit k=false:=Bool.eq_false_iff.mpr hf
    apply h
    apply Nat.eq_of_testBit_eq;intro i
    rw [Nat.zero_testBit]
    change (m &&& (1 <<< k)).testBit i=false
    rw [Nat.testBit_and,Nat.testBit_shiftLeft]
    by_cases hi:k=i
    · subst hi;simp [hfalse]
    · by_cases hle:k<=i
      · have hne:i - k≠0:=by omega
        have h1:(1:ℕ).testBit (i - k)=false:=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide:1<2^1) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hle,h1]
      · simp [hle]
  · intro ht h0
    have htb:=congrArg (fun n=>n.testBit k) h0
    rw [Nat.zero_testBit] at htb
    change (m &&& (1 <<< k)).testBit k=false at htb
    rw [Nat.testBit_and,Nat.testBit_shiftLeft] at htb
    simp [ht] at htb
theorem range_succ_cons:∀ n:ℕ,List.range (n+1)=0::(List.range n).map (·+1)
  | 0=>rfl
  | n+1=>by
    conv_lhs=>rw [List.range_succ,range_succ_cons n]
    rw [List.range_succ,List.map_append,List.map_singleton,List.cons_append]
theorem getD_eq_getElem0 {α:Type} (l:List α) (d:α) {i:ℕ} (hi:i<l.length) :
    l.getD i d=l[i]'hi:=by
  simp [List.getD,List.getElem?_eq_getElem hi]
theorem lor_shiftLeft_add0 {a b k:ℕ} (hb:b<2^k) :
    Nat.lor (Nat.shiftLeft a k) b=a*2^k+b:=by
  apply Nat.eq_of_testBit_eq;intro i
  change ((a <<< k) ||| b).testBit i=(a*2^k+b).testBit i
  rw [Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases hi:i<k
  · have hge:¬ k<=i:=by omega
    simp only [hge,decide_false,Bool.false_and,Bool.false_or,Nat.testBit_eq_decide_div_mod_eq]
    have hpow:2^k=2^i*(2*2^(k - i - 1)):=by
      rw [←Nat.pow_succ',← Nat.pow_add];congr 1;omega
    have hdiv:(a*2^k+b) / 2^i=2*(a*2^(k - i - 1))+b / 2^i:=by
      have hmul:a*2^k=2^i*(2*(a*2^(k - i - 1))):=by
        rw [hpow,← Nat.mul_assoc,Nat.mul_comm a (2^i),Nat.mul_assoc]
        congr 1;rw [←Nat.mul_assoc,Nat.mul_comm a 2,Nat.mul_assoc]
      rw [hmul,Nat.mul_add_div (Nat.pow_pos (by omega))]
    rw [hdiv,Nat.mul_add_mod]
  · have hge:k<=i:=by omega
    have hbf:b.testBit i=false:=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) hge))
    simp only [hge,decide_true,Bool.true_and,hbf,Bool.or_false,Nat.testBit_eq_decide_div_mod_eq]
    have hpow:2^i=2^k*2^(i - k):=by rw [←Nat.pow_add,Nat.add_sub_of_le hge]
    rw [hpow,← Nat.div_div_eq_div_mul,Nat.mul_comm a (2^k),
        Nat.mul_add_div (Nat.pow_pos (by omega)),Nat.div_eq_of_lt hb,Nat.add_zero]
def pieceWords (p:List ℕ) (k:ℕ):List (List ℕ):=
  (List.range k).map (pieceBlkW p)
theorem pieceWords_length (p:List ℕ) (k:ℕ):(pieceWords p k).length=k:=by
  simp [pieceWords]
theorem pieceWords_getLast (p:List ℕ) (k:ℕ) (hk:0<k) :
    (pieceWords p k).getLast (by intro h;have:=congrArg List.length h;simp [pieceWords] at this;omega) =
      pieceBlkW p (k - 1):=by
  cases k with
  | zero=>omega
  | succ m =>
    simp only [pieceWords,List.range_succ,List.map_append,List.map_cons,List.map_nil,
      List.getLast_append_singleton,Nat.add_sub_cancel]
theorem piece_eq_pieceWords :
    ∀ (P:List (List ℕ)) (hP:P≠[]),
      P.length<=7 →
      (∀ w∈P,PermW 8 w) →
      List.IsChain (WLink 8 2) P →
      List.Pairwise (fun u v=>¬ u ~r v) P →
      P=pieceWords (P.head hP) P.length:=by
  have hgen:∀ (k:ℕ) (P:List (List ℕ)) (p:List ℕ) (s:ℕ),
      P.length=k->s+k<=7 →
      (∀ w∈P,PermW 8 w) →
      List.IsChain (WLink 8 2) P →
      List.Pairwise (fun u v=>¬ u ~r v) P →
      (∀ hP:P≠[],P.head hP=pieceBlkW p s) →
      P=(List.range k).map (fun i=>pieceBlkW p (s+i)):=by
    intro k;induction k with
    | zero =>
      intro P _ _ hlen _ _ _ _ _
      cases P with | nil=>rfl | cons _ _=>simp at hlen
    | succ m ih =>
      intro P p s hlen hsk hperm hdoor hpw hhd
      cases P with
      | nil=>simp at hlen
      | cons v tl =>
        have hv:v=pieceBlkW p s:=hhd (List.cons_ne_nil _ _)
        subst hv
        cases tl with
        | nil =>
          have hm:m=0:=by simpa using hlen
          subst hm;simp
        | cons v2 tl2 =>
          have hvP:PermW 8 (pieceBlkW p s):=hperm _ List.mem_cons_self
          have hv2P:PermW 8 v2:=hperm _ (List.mem_cons_of_mem _ List.mem_cons_self)
          have hlink:WLink 8 2 (pieceBlkW p s) v2:=(List.isChain_cons_cons.mp hdoor).1
          have hnr:¬ pieceBlkW p s ~r v2:=(List.pairwise_cons.mp hpw).1 v2 List.mem_cons_self
          have hv2eq:v2=pieceBlkW p (s+1):=by
            exact door_of_link (by omega:3<=8) hvP hv2P hlink hnr
          have htl:=ih (v2::tl2) p (s+1) (by simpa using hlen) (by omega)
            (fun w hw=>hperm w (List.mem_cons_of_mem _ hw))
            (List.isChain_cons_cons.mp hdoor).2
            (List.pairwise_cons.mp hpw).2
            (fun _=>hv2eq)
          rw [htl,range_succ_cons]
          simp only [List.map_cons,Nat.add_zero,List.cons.injEq,true_and,List.map_map]
          apply List.map_congr_left
          intro i _;dsimp only [Function.comp_def];congr 1;omega
  intro P hP hlen hperm hdoor hpw
  have h:=hgen P.length P (P.head hP) 0 rfl (by omega) hperm hdoor hpw (fun _=>rfl)
  simpa [pieceWords] using h
theorem seam8W_of_wlink {u v:List ℕ} (hu:PermW 8 u) (hv:PermW 8 v) (h:WLink 8 3 u v) :
    ∃ ek<6,v=seam8W (u.rotate 7) ek:=by
  have hx:PermW 8 (u.rotate 7):=hu.rotate 7
  obtain ⟨a,b,c,Y,t0,t1,t2,hxe,hYl,hve,ht0,ht1,ht2,h01,h02,h12⟩:=
    seam_cases (by omega:3<=8) hx hv h
  match Y,hYl with
  | [y0,y1,y2,y3,y4],_ =>
    rw [hxe,hve]
    rcases ht0 with rfl | rfl | rfl<;>rcases ht1 with rfl | rfl | rfl<;>rcases ht2 with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl h01
      | exact absurd rfl h02
      | exact absurd rfl h12
      | exact ⟨0,by omega,rfl⟩
      | exact ⟨1,by omega,rfl⟩
      | exact ⟨2,by omega,rfl⟩
      | exact ⟨3,by omega,rfl⟩
      | exact ⟨4,by omega,rfl⟩
      | exact ⟨5,by omega,rfl⟩
theorem excBlk_of_deficit {p:List ℕ} (hp:PermW 8 p) {d:ℕ} (hd:d<=6) :
    enc8 ((pieceBlkW p (6 - d)).rotate 7) =
      match d with
      | 0=>excBlk6 (enc8 p) | 1=>excBlk5 (enc8 p) | 2=>excBlk4 (enc8 p)
      | 3=>excBlk3 (enc8 p) | 4=>excBlk2 (enc8 p) | 5=>excBlk1 (enc8 p)
      | _=>excBlk0 (enc8 p):=by
  have h:=excBlk_enc8 hp
  match d with
  | 0=>exact h.2.2.2.2.2.2.symm
  | 1=>exact h.2.2.2.2.2.1.symm
  | 2=>exact h.2.2.2.2.1.symm
  | 3=>exact h.2.2.2.1.symm
  | 4=>exact h.2.2.1.symm
  | 5=>exact h.2.1.symm
  | 6=>exact h.1.symm
  | _+7=>omega
def LInv (T:List ℕ) (U:List (List ℕ)):Prop:=
  ∀ c∈T,∃ w∈U,c=rot7 (enc8 w)
theorem lmem_spec (c:ℕ):∀ T:List ℕ,lmem c T=true->c∈T
  | [],h=>by cases h
  | x::xs,h=>by
    change sel(Nat.beq c x,true,lmem c xs)=true at h
    rw [N8Line1Local.cond_rec] at h
    cases hb:Nat.beq c x with
    | true=>rw [Nat.eq_of_beq_eq_true hb];exact List.mem_cons_self
    | false=>rw [hb] at h;exact List.mem_cons_of_mem x (lmem_spec c xs h)
theorem lmem_false_of_new {T:List ℕ} {U:List (List ℕ)}
    (hT:LInv T U) (hU:∀ u∈U,PermW 8 u) {v:List ℕ} (hv:PermW 8 v)
    (hnew:∀ u∈U,¬ u ~r v):lmem (rot7 (enc8 v)) T=false:=by
  cases hm:lmem (rot7 (enc8 v)) T with
  | false=>rfl
  | true =>
    exfalso
    rcases hT _ (lmem_spec _ T hm) with ⟨u,hu,he⟩
    exact hnew u hu ((rot7_enc8_eq_iff (hU u hu) hv).mp he.symm)
theorem linv_cons {T:List ℕ} {U:List (List ℕ)} (h:LInv T U) (v:List ℕ) :
    LInv (rot7 (enc8 v)::T) (U++[v]):=by
  intro c hc
  rcases List.mem_cons.mp hc with rfl | h1
  · exact ⟨v,by simp,rfl⟩
  · rcases h c h1 with ⟨u,hu,he⟩;exact ⟨u,List.mem_append_left _ hu,he⟩
theorem linv_mono {T:List ℕ} {U1 U2:List (List ℕ)} (h:LInv T U1) (hsub:∀ u∈U1,u∈U2) :
    LInv T U2:=fun c hc=>let ⟨u,hu,he⟩:=h c hc;⟨u,hsub u hu,he⟩
theorem pushPiece_complete_aux :
    ∀ (k:ℕ) (p:List ℕ) (s:ℕ) (T:List ℕ) (U:List (List ℕ)),
      0<k->s+k ≤ 7->PermW 8 p->LInv T U->(∀ u∈U,PermW 8 u) →
      (∀ i<k,∀ u∈U,¬ u ~r pieceBlkW p (s+i)) →
      (∀ i<k,∀ j<k,i<j->¬ pieceBlkW p (s+i) ~r pieceBlkW p (s+j)) →
      ∃ T',pushPiece k (enc8 (pieceBlkW p s)) T=some (enc8 ((pieceBlkW p (s+k - 1)).rotate 7),T') ∧
        LInv T' (U++(List.range k).map (fun i=>pieceBlkW p (s+i)))
  | 0,_,_,_,_,hk,_,_,_,_,_,_=>by omega
  | 1,p,s,T,U,_,hsk,hp,hT,hU,hnew,_=>by
    have hps:=permW_pieceBlkW hp (by omega:s<7)
    have hlm:=lmem_false_of_new hT hU hps (hnew 0 (by omega))
    change ∃ T',sel(lmem (rot7 (enc8 (pieceBlkW p s))) T,none,
      some (exc8 (enc8 (pieceBlkW p s)),rot7 (enc8 (pieceBlkW p s))::T))=_/\_
    rw [N8Line1Local.cond_rec,hlm,exc8_enc8 hps]
    refine ⟨rot7 (enc8 (pieceBlkW p s))::T,?_,?_⟩
    · simp only [Bool.cond_false,Nat.add_sub_cancel]
    · simpa using linv_cons hT (pieceBlkW p s)
  | m+2,p,s,T,U,_,hsk,hp,hT,hU,hnew,hpw=>by
    have hps:=permW_pieceBlkW hp (by omega:s<7)
    have hlm:=lmem_false_of_new hT hU hps (hnew 0 (by omega))
    have hstep:pushPiece (m+2) (enc8 (pieceBlkW p s)) T =
        pushPiece (m+1) (doorc8 (exc8 (enc8 (pieceBlkW p s)))) (rot7 (enc8 (pieceBlkW p s))::T):=by
      change sel(lmem (rot7 (enc8 (pieceBlkW p s))) T,none,_)=_
      rw [N8Line1Local.cond_rec,hlm];rfl
    rw [hstep,exc8_enc8 hps,doorc8_enc8 (hps.rotate 7)]
    have hnext:doorW ((pieceBlkW p s).rotate 7)=pieceBlkW p (s+1):=rfl
    rw [hnext]
    have hU':∀ u∈U++[pieceBlkW p s],PermW 8 u:=by
      intro u hu;rcases List.mem_append.mp hu with h | h
      · exact hU u h
      · rw [List.mem_singleton.mp h];exact hps
    have hnew':∀ i<m+1,∀ u∈U++[pieceBlkW p s],¬ u ~r pieceBlkW p (s+1+i):=by
      intro i hi u hu
      rcases List.mem_append.mp hu with h | h
      · rw [show s+1+i=s+(i+1) by omega];exact hnew (i+1) (by omega) u h
      · rw [List.mem_singleton.mp h,show s+1+i=s+(i+1) by omega]
        exact hpw 0 (by omega) (i+1) (by omega) (by omega)
    have hpw':∀ i<m+1,∀ j<m+1,i<j->¬ pieceBlkW p (s+1+i) ~r pieceBlkW p (s+1+j):=by
      intro i hi j hj hij
      rw [show s+1+i=s+(i+1) by omega,show s+1+j=s+(j+1) by omega]
      exact hpw (i+1) (by omega) (j+1) (by omega) (by omega)
    rcases pushPiece_complete_aux (m+1) p (s+1) (rot7 (enc8 (pieceBlkW p s))::T) (U++[pieceBlkW p s])
        (by omega) (by omega) hp (linv_cons hT (pieceBlkW p s)) hU' hnew' hpw' with ⟨T',hpp,hT'⟩
    refine ⟨T',?_,?_⟩
    · rw [show s+(m+2) - 1=s+1+(m+1) - 1 by omega];exact hpp
    · refine linv_mono hT' (fun u hu=>?_)
      rw [List.append_assoc] at hu
      rcases List.mem_append.mp hu with h | h
      · exact List.mem_append_left _ h
      · apply List.mem_append_right
        rw [range_succ_cons]
        simp only [List.map_cons,Nat.add_zero,List.singleton_append,List.mem_cons] at h ⊢
        rcases h with rfl | h2
        · exact Or.inl rfl
        · right;rcases List.mem_map.mp h2 with ⟨i,hi,rfl⟩
          rw [List.map_map]
          exact List.mem_map.mpr ⟨i,hi,by dsimp only [Function.comp_def];congr 1;omega⟩
theorem pushPiece_complete {p:List ℕ} {k:ℕ} {T:List ℕ} {U:List (List ℕ)}
    (hk1:0<k) (hk7:k ≤ 7) (hp:PermW 8 p) (hT:LInv T U) (hU:∀ u∈U,PermW 8 u)
    (hnew:∀ w∈pieceWords p k,∀ u∈U,¬ u ~r w)
    (hpw:List.Pairwise (fun a b=>¬ a ~r b) (pieceWords p k)) :
    ∃ T',pushPiece k (enc8 p) T=some (enc8 ((pieceBlkW p (k - 1)).rotate 7),T') ∧
      LInv T' (U++pieceWords p k):=by
  have hnew':∀ i<k,∀ u∈U,¬ u ~r pieceBlkW p (0+i):=fun i hi u hu=>by
    simpa using hnew (pieceBlkW p i) (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩) u hu
  have hpw':∀ i<k,∀ j<k,i<j->¬ pieceBlkW p (0+i) ~r pieceBlkW p (0+j):=by
    intro i hi j hj hij
    have hpwi:=List.pairwise_iff_getElem.mp hpw i j (by simp [pieceWords];omega) (by simp [pieceWords];omega) hij
    simpa [pieceWords] using hpwi
  have h:=pushPiece_complete_aux k p 0 T U hk1 (by omega) hp hT hU hnew' hpw'
  simpa [pieceWords,pieceBlkW] using h
theorem enc8_range8:enc8 (List.range' 1 8)=pId24:=by decide
theorem permW8_range0:PermW 8 (List.range' 1 8):=
  ⟨by decide,rfl,fun a=>by
    change a∈[1,2,3,4,5,6,7,8]<->1<=a/\a<=8
    simp only [List.mem_cons,List.not_mem_nil,or_false];omega⟩
theorem two_zeros_seam5 {P0 P1:List (List ℕ)}
    (hC:IsWChain 8 [P0,P1]) (h0:P0.length=7) (h1:P1.length=7) :
    P1.head (hC.pieces_ne P1 (by simp))=seam5W ((P0.getLast (hC.pieces_ne P0 (by simp))).rotate 7):=by
  have hne0:=hC.pieces_ne P0 (by simp)
  have hne1:=hC.pieces_ne P1 (by simp)
  set e:=P0.head hne0
  have he:PermW 8 e:=hC.words P0 (by simp) e (List.head_mem hne0)
  have hR:=hC.relabel he
  set Q0:=P0.map (List.map (relab e))
  set Q1:=P1.map (List.map (relab e))
  have hQ0ne:Q0≠[]:=by simpa [Q0] using hne0
  have hQ1ne:Q1≠[]:=by simpa [Q1] using hne1
  have hQ0len:Q0.length=7:=by simp [Q0,h0]
  have hQ1len:Q1.length=7:=by simp [Q1,h1]
  have hQ0hd:Q0.head hQ0ne=List.range' 1 8:=by
    simp only [Q0,List.head_map]
    rw [show P0.head hne0=e from rfl,map_relab_self he.1,he.2.1]
  have hQ0pw:List.Pairwise (fun u v=>¬ u ~r v) (Q0++Q1):=by
    simpa [relabChain,Q0,Q1] using hR.classes
  have hQ0eq:Q0=pieceWords (List.range' 1 8) 7:=by
    rw [←hQ0hd,← hQ0len]
    exact piece_eq_pieceWords Q0 hQ0ne (by omega)
      (hR.words Q0 (by simp [relabChain,Q0]))
      (hR.doors Q0 (by simp [relabChain,Q0]))
      (List.pairwise_append.mp hQ0pw).1
  have hQ1eq:Q1=pieceWords (Q1.head hQ1ne) 7:=by
    rw [←hQ1len]
    exact piece_eq_pieceWords Q1 hQ1ne (by omega)
      (hR.words Q1 (by simp [relabChain,Q1]))
      (hR.doors Q1 (by simp [relabChain,Q1]))
      (List.pairwise_append.mp hQ0pw).2.1
  have hseam:WLink 8 3 (Q0.getLast hQ0ne) (Q1.head hQ1ne):=
    (List.isChain_cons_cons.mp hR.seams).1 hQ0ne hQ1ne
  have hQ0last:PermW 8 (Q0.getLast hQ0ne):=hR.words Q0 (by simp [relabChain,Q0]) _ (List.getLast_mem hQ0ne)
  have hQ1hdP:PermW 8 (Q1.head hQ1ne):=hR.words Q1 (by simp [relabChain,Q1]) _ (List.head_mem hQ1ne)
  obtain ⟨ek,hek6,hekEq⟩:=seam8W_of_wlink hQ0last hQ1hdP hseam
  have hpp0:∃ T0,pushPiece 7 pId24 []=some (enc8 ((Q0.getLast hQ0ne).rotate 7),T0)/\LInv T0 Q0:=by
    rw [←enc8_range8]
    have h:=pushPiece_complete (k:=7) (by omega) (by omega) permW8_range0
      (fun _ h=>False.elim (List.not_mem_nil h)) (fun _ h=>False.elim (List.not_mem_nil h))
      (fun _ _ _ h=>False.elim (List.not_mem_nil h)) (hQ0eq▸(List.pairwise_append.mp hQ0pw).1)
    rcases h with ⟨T0,hpp,hT0⟩
    have hgl:Q0.getLast hQ0ne=pieceBlkW (List.range' 1 8) 6:=by
      have:=pieceWords_getLast (List.range' 1 8) 7 (by omega)
      simpa [←hQ0eq] using this
    rw [hgl];exact ⟨T0,hpp,by simpa [←hQ0eq] using hT0⟩
  rcases hpp0 with ⟨T0,hpp0_eq,hT0⟩
  have hpp1:∃ T1,pushPiece 7 (seam8 (enc8 ((Q0.getLast hQ0ne).rotate 7)) ek) T0 =
      some (enc8 ((pieceBlkW (Q1.head hQ1ne) 6).rotate 7),T1)/\LInv T1 (Q0++Q1):=by
    rw [seam8_enc8 (hQ0last.rotate 7),← hekEq]
    have h:=pushPiece_complete (by omega) (by omega) hQ1hdP hT0
      (hR.words Q0 (by simp [relabChain,Q0]))
      (fun w hw u hu=>(List.pairwise_append.mp hQ0pw).2.2 u hu w (hQ1eq▸hw))
      (hQ1eq▸(List.pairwise_append.mp hQ0pw).2.1)
    simpa [←hQ1eq] using h
  rcases hpp1 with ⟨T1,hpp1_eq,_⟩
  have hek5:ek=5:=by
    have hok:=N8Line1Local.two_zeros_seam5_ok
    unfold checkTwoZerosSeam5 at hok
    rw [hpp0_eq] at hok;dsimp only at hok
    simp only [Bool.and_eq_true] at hok
    have hcase:ek=0\/ek=1\/ek=2\/ek=3\/ek=4\/ek=5:=by omega
    rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
    · have:=hok.1.1.1.1;rw [hpp1_eq] at this;cases this
    · have:=hok.1.1.1.2;rw [hpp1_eq] at this;cases this
    · have:=hok.1.1.2;rw [hpp1_eq] at this;cases this
    · have:=hok.1.2;rw [hpp1_eq] at this;cases this
    · have:=hok.2;rw [hpp1_eq] at this;cases this
    · rfl
  subst hek5
  have h1':(P1.head hne1).map (relab e)=(seam5W ((P0.getLast hne0).rotate 7)).map (relab e):=by
    have hQ1h:Q1.head hQ1ne=(P1.head hne1).map (relab e):=by simp [Q1,List.head_map]
    have hQ0g:Q0.getLast hQ0ne=(P0.getLast hne0).map (relab e):=by simp [Q0,List.getLast_map]
    rw [←hQ1h,hekEq,hQ0g,← List.map_rotate,← map_seam8W _ _ ((hC.words P0 (by simp) _ (List.getLast_mem hne0)).rotate 7).2.1 5]
    rfl
  have hw1:=hC.words P1 (by simp) _ (List.head_mem hne1)
  have hw2:=permW_seam5W ((hC.words P0 (by simp) _ (List.getLast_mem hne0)).rotate 7)
  have hu1:∀ a∈P1.head hne1,a∈e:=fun a ha=>(he.2.2 a).mpr ((hw1.2.2 a).mp ha)
  have hu2:∀ a∈seam5W ((P0.getLast hne0).rotate 7),a∈e:=fun a ha=>(he.2.2 a).mpr ((hw2.2.2 a).mp ha)
  have:=congrArg (List.map (unrelab e)) h1'
  rwa [map_unrelab_relab hu1,map_unrelab_relab hu2] at this
theorem pushS5Zeros_complete :
    ∀ (k:ℕ) (y:List ℕ) (T:List ℕ) (U:List (List ℕ)),
      PermW 8 y->LInv T U->(∀ u∈U,PermW 8 u) →
      (∀ z<k,∀ s<7,∀ u∈U,¬ u ~r pieceBlkW (seam5W (stepZPowW z y)) s) →
      (∀ z1<k,∀ s1<7,∀ z2<k,∀ s2<7,(z1<z2\/(z1=z2/\s1<s2)) →
        ¬ pieceBlkW (seam5W (stepZPowW z1 y)) s1 ~r pieceBlkW (seam5W (stepZPowW z2 y)) s2) →
      ∃ T',pushS5Zeros k (enc8 y) T=some (enc8 (stepZPowW k y),T') ∧
        LInv T' (U++((List.range k).map (fun z=>pieceWords (seam5W (stepZPowW z y)) 7)).flatten)
  | 0,y,T,U,_,hT,_,_,_=>⟨T,rfl,by simpa using hT⟩
  | k+1,y,T,U,hy,hT,hU,hnew,hpw=>by
    have hp0:=permW_seam5W hy
    have hpp0:∃ T0,pushPiece 7 (seam5 (enc8 y)) T=some (enc8 (stepZ1W y),T0) ∧
        LInv T0 (U++pieceWords (seam5W y) 7):=by
      rw [seam5_enc8 hy]
      have h:=pushPiece_complete (k:=7) (by omega) (by omega) hp0 hT hU
        (fun w hw u hu=>by
          rcases List.mem_map.mp hw with ⟨s,hs,rfl⟩
          exact hnew 0 (by omega) s (List.mem_range.mp hs) u hu)
        (by
          rw [List.pairwise_iff_getElem]
          intro i j hi hj hij
          simp only [pieceWords,List.length_map,List.length_range] at hi hj
          simp only [pieceWords,List.getElem_map,List.getElem_range]
          exact hpw 0 (by omega) i hi 0 (by omega) j hj (Or.inr ⟨rfl,hij⟩))
      exact h
    rcases hpp0 with ⟨T0,hpp0_eq,hT0⟩
    change ∃ T',(match pushPiece 7 (seam5 (enc8 y)) T with | none=>none | some p=>pushS5Zeros k p.1 p.2)=_/\_
    rw [hpp0_eq];dsimp only
    have hy1:=permW_stepZ1W hy
    have hU0:∀ u∈U++pieceWords (seam5W y) 7,PermW 8 u:=by
      intro u hu;rcases List.mem_append.mp hu with h | h
      · exact hU u h
      · rcases List.mem_map.mp h with ⟨s,hs,rfl⟩
        exact permW_pieceBlkW hp0 (List.mem_range.mp hs)
    have hnew':∀ z<k,∀ s<7,∀ u∈U++pieceWords (seam5W y) 7,
        ¬ u ~r pieceBlkW (seam5W (stepZPowW z (stepZ1W y))) s:=by
      intro z hz s hs u hu
      rcases List.mem_append.mp hu with h | h
      · exact hnew (z+1) (by omega) s hs u h
      · rcases List.mem_map.mp h with ⟨s0,hs0,rfl⟩
        exact hpw 0 (by omega) s0 (List.mem_range.mp hs0) (z+1) (by omega) s hs (Or.inl (by omega))
    have hpw':∀ z1<k,∀ s1<7,∀ z2<k,∀ s2<7,(z1<z2\/(z1=z2/\s1<s2)) →
        ¬ pieceBlkW (seam5W (stepZPowW z1 (stepZ1W y))) s1 ~r pieceBlkW (seam5W (stepZPowW z2 (stepZ1W y))) s2:=by
      intro z1 hz1 s1 hs1 z2 hz2 s2 hs2 hord
      exact hpw (z1+1) (by omega) s1 hs1 (z2+1) (by omega) s2 hs2 (by rcases hord with h | ⟨rfl,h⟩;exact Or.inl (by omega);exact Or.inr ⟨rfl,h⟩)
    rcases pushS5Zeros_complete k (stepZ1W y) T0 (U++pieceWords (seam5W y) 7) hy1 hT0 hU0 hnew' hpw' with ⟨T',hps,hT'⟩
    refine ⟨T',hps,linv_mono hT' (fun u hu=>?_)⟩
    rw [List.append_assoc] at hu
    rcases List.mem_append.mp hu with h | h
    · exact List.mem_append_left _ h
    · apply List.mem_append_right
      rw [range_succ_cons,List.map_cons,List.flatten_cons]
      rcases List.mem_append.mp h with h1 | h2
      · exact List.mem_append_left _ h1
      · apply List.mem_append_right
        simpa [stepZPowW,List.map_map,Function.comp_def] using h2
theorem fiveZeroColl {P0 Z1 Z2 Z3 Z4 Z5 P6:List (List ℕ)}
    (hC:IsWChain 8 [P0,Z1,Z2,Z3,Z4,Z5,P6])
    (h0_1:1<=7 - P0.length) (h0_5:7 - P0.length<=5)
    (hz1:Z1.length=7) (hz2:Z2.length=7) (hz3:Z3.length=7)
    (hz4:Z4.length=7) (hz5:Z5.length=7)
    (h6_1:1<=7 - P6.length) (h6_5:7 - P6.length<=5) :
    7<=(7 - P0.length)+(7 - P6.length):=by
  by_contra hlt
  have hle6:(7 - P0.length)+(7 - P6.length)<=6:=by omega
  have hne0:=hC.pieces_ne P0 (by simp)
  set e:=P0.head hne0
  have he:PermW 8 e:=hC.words P0 (by simp) e (List.head_mem hne0)
  have hR:=hC.relabel he
  set Q0:=P0.map (List.map (relab e))
  set R1:=Z1.map (List.map (relab e))
  set R2:=Z2.map (List.map (relab e))
  set R3:=Z3.map (List.map (relab e))
  set R4:=Z4.map (List.map (relab e))
  set R5:=Z5.map (List.map (relab e))
  set Q6:=P6.map (List.map (relab e))
  have hRlist:relabChain e [P0,Z1,Z2,Z3,Z4,Z5,P6]=[Q0,R1,R2,R3,R4,R5,Q6]:=rfl
  rw [hRlist] at hR
  have hd1:=7 - P0.length
  have hd2:=7 - P6.length
  have hQ0l:Q0.length=7 - (7 - P0.length):=by simp [Q0];omega
  have hQ6l:Q6.length=7 - (7 - P6.length):=by simp [Q6];omega
  have hR1l:R1.length=7:=by simp [R1,hz1]
  have hR2l:R2.length=7:=by simp [R2,hz2]
  have hR3l:R3.length=7:=by simp [R3,hz3]
  have hR4l:R4.length=7:=by simp [R4,hz4]
  have hR5l:R5.length=7:=by simp [R5,hz5]
  have hQ0ne:=hR.pieces_ne Q0 (by simp)
  have hR1ne:=hR.pieces_ne R1 (by simp)
  have hR2ne:=hR.pieces_ne R2 (by simp)
  have hR3ne:=hR.pieces_ne R3 (by simp)
  have hR4ne:=hR.pieces_ne R4 (by simp)
  have hR5ne:=hR.pieces_ne R5 (by simp)
  have hQ6ne:=hR.pieces_ne Q6 (by simp)
  have hpwAll:List.Pairwise (fun u v=>¬ u ~r v) (Q0++R1++R2++R3++R4++R5++Q6):=by
    simpa [List.flatten,List.append_assoc] using hR.classes
  have hs12:R2.head hR2ne=seam5W ((R1.getLast hR1ne).rotate 7):=
    two_zeros_seam5 (hR.infix ⟨[Q0],[R3,R4,R5,Q6],by simp⟩) hR1l hR2l
  have hs23:R3.head hR3ne=seam5W ((R2.getLast hR2ne).rotate 7):=
    two_zeros_seam5 (hR.infix ⟨[Q0,R1],[R4,R5,Q6],by simp⟩) hR2l hR3l
  have hs34:R4.head hR4ne=seam5W ((R3.getLast hR3ne).rotate 7):=
    two_zeros_seam5 (hR.infix ⟨[Q0,R1,R2],[R5,Q6],by simp⟩) hR3l hR4l
  have hs45:R5.head hR5ne=seam5W ((R4.getLast hR4ne).rotate 7):=
    two_zeros_seam5 (hR.infix ⟨[Q0,R1,R2,R3],[Q6],by simp⟩) hR4l hR5l
  have hQ0hd:Q0.head hQ0ne=List.range' 1 8:=by
    simp only [Q0,List.head_map]
    rw [show P0.head hne0=e from rfl,map_relab_self he.1,he.2.1]
  have hpwSplit:∀ (A B:List (List ℕ)),List.Pairwise (fun u v=>¬ u ~r v) (A++B) →
      List.Pairwise (fun u v=>¬ u ~r v) A/\List.Pairwise (fun u v=>¬ u ~r v) B ∧
      ∀ a∈A,∀ b∈B,¬ a ~r b:=fun A B h=>List.pairwise_append.mp h
  have h012345_6:=hpwSplit _ Q6 hpwAll
  have h01234_5:=hpwSplit _ R5 h012345_6.1
  have h0123_4:=hpwSplit _ R4 h01234_5.1
  have h012_3:=hpwSplit _ R3 h0123_4.1
  have h01_2:=hpwSplit _ R2 h012_3.1
  have h0_1':=hpwSplit Q0 R1 h01_2.1
  have hQ0eq:Q0=pieceWords (List.range' 1 8) Q0.length:=by
    rw [←hQ0hd];exact piece_eq_pieceWords Q0 hQ0ne (hR.size_le Q0 (by simp)) (hR.words Q0 (by simp)) (hR.doors Q0 (by simp)) h0_1'.1
  have hR1eq:R1=pieceWords (R1.head hR1ne) 7:=by
    rw [←hR1l];exact piece_eq_pieceWords R1 hR1ne (by omega) (hR.words R1 (by simp)) (hR.doors R1 (by simp)) h0_1'.2.1
  have hR2eq:R2=pieceWords (R2.head hR2ne) 7:=by
    rw [←hR2l];exact piece_eq_pieceWords R2 hR2ne (by omega) (hR.words R2 (by simp)) (hR.doors R2 (by simp)) h01_2.2.1
  have hR3eq:R3=pieceWords (R3.head hR3ne) 7:=by
    rw [←hR3l];exact piece_eq_pieceWords R3 hR3ne (by omega) (hR.words R3 (by simp)) (hR.doors R3 (by simp)) h012_3.2.1
  have hR4eq:R4=pieceWords (R4.head hR4ne) 7:=by
    rw [←hR4l];exact piece_eq_pieceWords R4 hR4ne (by omega) (hR.words R4 (by simp)) (hR.doors R4 (by simp)) h0123_4.2.1
  have hR5eq:R5=pieceWords (R5.head hR5ne) 7:=by
    rw [←hR5l];exact piece_eq_pieceWords R5 hR5ne (by omega) (hR.words R5 (by simp)) (hR.doors R5 (by simp)) h01234_5.2.1
  have hQ6eq:Q6=pieceWords (Q6.head hQ6ne) Q6.length:=
    piece_eq_pieceWords Q6 hQ6ne (hR.size_le Q6 (by simp)) (hR.words Q6 (by simp)) (hR.doors Q6 (by simp)) h012345_6.2.1
  have hQ0lastP:PermW 8 (Q0.getLast hQ0ne):=hR.words Q0 (by simp) _ (List.getLast_mem hQ0ne)
  have hR1hdP:PermW 8 (R1.head hR1ne):=hR.words R1 (by simp) _ (List.head_mem hR1ne)
  have hR5lastP:PermW 8 (R5.getLast hR5ne):=hR.words R5 (by simp) _ (List.getLast_mem hR5ne)
  have hQ6hdP:PermW 8 (Q6.head hQ6ne):=hR.words Q6 (by simp) _ (List.head_mem hQ6ne)
  have hseams:=hR.seams
  obtain ⟨ek0,hek0,hR1hd_eq⟩:=seam8W_of_wlink hQ0lastP hR1hdP ((List.isChain_cons_cons.mp hseams).1 hQ0ne hR1ne)
  have hs56:WLink 8 3 (R5.getLast hR5ne) (Q6.head hQ6ne):=by
    have h1:=(List.isChain_cons_cons.mp hseams).2
    have h2:=(List.isChain_cons_cons.mp h1).2
    have h3:=(List.isChain_cons_cons.mp h2).2
    have h4:=(List.isChain_cons_cons.mp h3).2
    have h5:=(List.isChain_cons_cons.mp h4).2
    exact (List.isChain_cons_cons.mp h5).1 hR5ne hQ6ne
  obtain ⟨ek6,hek6,hQ6hd_eq⟩:=seam8W_of_wlink hR5lastP hQ6hdP hs56
  have hpp0:∃ T0,pushPiece (7 - (7 - P0.length)) pId24 []=some (enc8 ((Q0.getLast hQ0ne).rotate 7),T0)/\LInv T0 Q0:=by
    rw [←enc8_range8,← hQ0l]
    have h:=pushPiece_complete (k:=Q0.length) (by omega) (by omega) permW8_range0
      (fun _ h=>False.elim (List.not_mem_nil h)) (fun _ h=>False.elim (List.not_mem_nil h))
      (fun _ _ _ h=>False.elim (List.not_mem_nil h)) (hQ0eq▸h0_1'.1)
    rcases h with ⟨T0,hpp,hT0⟩
    have hgl:Q0.getLast hQ0ne=pieceBlkW (List.range' 1 8) (Q0.length - 1):=by
      have:=pieceWords_getLast (List.range' 1 8) Q0.length (by omega);simpa [←hQ0eq] using this
    rw [hgl];exact ⟨T0,hpp,by simpa [←hQ0eq] using hT0⟩
  rcases hpp0 with ⟨T0,hpp0_eq,hT0⟩
  have hpp1:∃ T1,pushPiece 7 (seam8 (enc8 ((Q0.getLast hQ0ne).rotate 7)) ek0) T0 =
      some (enc8 ((R1.getLast hR1ne).rotate 7),T1)/\LInv T1 (Q0++R1):=by
    rw [seam8_enc8 (hQ0lastP.rotate 7),← hR1hd_eq]
    have h:=pushPiece_complete (by omega) (by omega) hR1hdP hT0 (hR.words Q0 (by simp))
      (fun w hw u hu=>h0_1'.2.2 u hu w (hR1eq▸hw)) (hR1eq▸h0_1'.2.1)
    rcases h with ⟨T1,hpp,hT1⟩
    have hgl:R1.getLast hR1ne=pieceBlkW (R1.head hR1ne) 6:=by
      have:=pieceWords_getLast (R1.head hR1ne) 7 (by omega);simpa [←hR1eq] using this
    rw [hgl];exact ⟨T1,hpp,by simpa [←hR1eq] using hT1⟩
  rcases hpp1 with ⟨T1,hpp1_eq,hT1⟩
  have hU01:∀ u∈Q0++R1,PermW 8 u:=fun u hu=>by
    rcases List.mem_append.mp hu with h | h;exact hR.words Q0 (by simp) u h;exact hR.words R1 (by simp) u h
  have hpp2:∃ T2,pushPiece 7 (seam5 (enc8 ((R1.getLast hR1ne).rotate 7))) T1 =
      some (enc8 ((R2.getLast hR2ne).rotate 7),T2)/\LInv T2 (Q0++R1++R2):=by
    rw [seam5_enc8 ((hR.words R1 (by simp) _ (List.getLast_mem hR1ne)).rotate 7),← hs12]
    have h:=pushPiece_complete (by omega) (by omega) (hR.words R2 (by simp) _ (List.head_mem hR2ne)) hT1 hU01
      (fun w hw u hu=>h01_2.2.2 u hu w (hR2eq▸hw)) (hR2eq▸h01_2.2.1)
    rcases h with ⟨T2,hpp,hT2⟩
    have hgl:R2.getLast hR2ne=pieceBlkW (R2.head hR2ne) 6:=by
      have:=pieceWords_getLast (R2.head hR2ne) 7 (by omega);simpa [←hR2eq] using this
    rw [hgl];exact ⟨T2,hpp,by simpa [←hR2eq] using hT2⟩
  rcases hpp2 with ⟨T2,hpp2_eq,hT2⟩
  have hU02:∀ u∈Q0++R1++R2,PermW 8 u:=fun u hu=>by
    rcases List.mem_append.mp hu with h | h;exact hU01 u h;exact hR.words R2 (by simp) u h
  have hpp3:∃ T3,pushPiece 7 (seam5 (enc8 ((R2.getLast hR2ne).rotate 7))) T2 =
      some (enc8 ((R3.getLast hR3ne).rotate 7),T3)/\LInv T3 (Q0++R1++R2++R3):=by
    rw [seam5_enc8 ((hR.words R2 (by simp) _ (List.getLast_mem hR2ne)).rotate 7),← hs23]
    have h:=pushPiece_complete (by omega) (by omega) (hR.words R3 (by simp) _ (List.head_mem hR3ne)) hT2 hU02
      (fun w hw u hu=>h012_3.2.2 u hu w (hR3eq▸hw)) (hR3eq▸h012_3.2.1)
    rcases h with ⟨T3,hpp,hT3⟩
    have hgl:R3.getLast hR3ne=pieceBlkW (R3.head hR3ne) 6:=by
      have:=pieceWords_getLast (R3.head hR3ne) 7 (by omega);simpa [←hR3eq] using this
    rw [hgl];exact ⟨T3,hpp,by simpa [←hR3eq] using hT3⟩
  rcases hpp3 with ⟨T3,hpp3_eq,hT3⟩
  have hU03:∀ u∈Q0++R1++R2++R3,PermW 8 u:=fun u hu=>by
    rcases List.mem_append.mp hu with h | h;exact hU02 u h;exact hR.words R3 (by simp) u h
  have hpp4:∃ T4,pushPiece 7 (seam5 (enc8 ((R3.getLast hR3ne).rotate 7))) T3 =
      some (enc8 ((R4.getLast hR4ne).rotate 7),T4)/\LInv T4 (Q0++R1++R2++R3++R4):=by
    rw [seam5_enc8 ((hR.words R3 (by simp) _ (List.getLast_mem hR3ne)).rotate 7),← hs34]
    have h:=pushPiece_complete (by omega) (by omega) (hR.words R4 (by simp) _ (List.head_mem hR4ne)) hT3 hU03
      (fun w hw u hu=>h0123_4.2.2 u hu w (hR4eq▸hw)) (hR4eq▸h0123_4.2.1)
    rcases h with ⟨T4,hpp,hT4⟩
    have hgl:R4.getLast hR4ne=pieceBlkW (R4.head hR4ne) 6:=by
      have:=pieceWords_getLast (R4.head hR4ne) 7 (by omega);simpa [←hR4eq] using this
    rw [hgl];exact ⟨T4,hpp,by simpa [←hR4eq] using hT4⟩
  rcases hpp4 with ⟨T4,hpp4_eq,hT4⟩
  have hU04:∀ u∈Q0++R1++R2++R3++R4,PermW 8 u:=fun u hu=>by
    rcases List.mem_append.mp hu with h | h;exact hU03 u h;exact hR.words R4 (by simp) u h
  have hpp5:∃ T5,pushPiece 7 (seam5 (enc8 ((R4.getLast hR4ne).rotate 7))) T4 =
      some (enc8 ((R5.getLast hR5ne).rotate 7),T5)/\LInv T5 (Q0++R1++R2++R3++R4++R5):=by
    rw [seam5_enc8 ((hR.words R4 (by simp) _ (List.getLast_mem hR4ne)).rotate 7),← hs45]
    have h:=pushPiece_complete (by omega) (by omega) (hR.words R5 (by simp) _ (List.head_mem hR5ne)) hT4 hU04
      (fun w hw u hu=>h01234_5.2.2 u hu w (hR5eq▸hw)) (hR5eq▸h01234_5.2.1)
    rcases h with ⟨T5,hpp,hT5⟩
    have hgl:R5.getLast hR5ne=pieceBlkW (R5.head hR5ne) 6:=by
      have:=pieceWords_getLast (R5.head hR5ne) 7 (by omega);simpa [←hR5eq] using this
    rw [hgl];exact ⟨T5,hpp,by simpa [←hR5eq] using hT5⟩
  rcases hpp5 with ⟨T5,hpp5_eq,hT5⟩
  have hU05:∀ u∈Q0++R1++R2++R3++R4++R5,PermW 8 u:=fun u hu=>by
    rcases List.mem_append.mp hu with h | h;exact hU04 u h;exact hR.words R5 (by simp) u h
  have hpp6:∃ T6,pushPiece (7 - (7 - P6.length)) (seam8 (enc8 ((R5.getLast hR5ne).rotate 7)) ek6) T5 =
      some (enc8 ((pieceBlkW (Q6.head hQ6ne) (Q6.length - 1)).rotate 7),T6):=by
    rw [seam8_enc8 (hR5lastP.rotate 7),← hQ6hd_eq,← hQ6l]
    have h:=pushPiece_complete (by omega) (by omega) hQ6hdP hT5 hU05
      (fun w hw u hu=>h012345_6.2.2 u hu w (hQ6eq▸hw)) (hQ6eq▸h012345_6.2.1)
    rcases h with ⟨T6,hpp,_⟩;exact ⟨T6,hpp⟩
  rcases hpp6 with ⟨T6,hpp6_eq⟩
  have hs4_eq:pushS5Zeros 4 (enc8 ((R1.getLast hR1ne).rotate 7)) T1 =
      some (enc8 ((R5.getLast hR5ne).rotate 7),T5):=by
    change (match pushPiece 7 (seam5 (enc8 ((R1.getLast hR1ne).rotate 7))) T1 with
      | none=>none
      | some p=>match pushPiece 7 (seam5 p.1) p.2 with
        | none=>none
        | some p=>match pushPiece 7 (seam5 p.1) p.2 with
          | none=>none
          | some p=>match pushPiece 7 (seam5 p.1) p.2 with
            | none=>none
            | some p=>some (p.1,p.2))=_
    rw [hpp2_eq];dsimp only
    rw [hpp3_eq];dsimp only
    rw [hpp4_eq];dsimp only
    rw [hpp5_eq]
  have hok:=N8Line1Local.fiveZeroColl_ok
  unfold checkFiveZeroColl at hok
  have hchk:∀ d1,1 ≤ d1->d1 ≤ 5 →
      match pushPiece (Nat.sub 7 d1) pId24 [] with
      | none=>true
      | some p0 =>
        let chkEk0 (ek0:Nat):Bool:=
          match pushPiece 7 (seam8 p0.1 ek0) p0.2 with
          | none=>true
          | some p1 =>
            match pushS5Zeros 4 p1.1 p1.2 with
            | none=>true
            | some p5 =>
              let chkEk6 (ek6:Nat):Bool:=
                let chkD2 (d2:Nat):Bool:=
                  sel(Nat.ble (Nat.add d1 d2) 6,
                    match pushPiece (Nat.sub 7 d2) (seam8 p5.1 ek6) p5.2 with
                    | none=>true
                    | some _=>false,
                    true)
                chkD2 1&&chkD2 2&&chkD2 3&&chkD2 4&&chkD2 5
              chkEk6 0&&chkEk6 1&&chkEk6 2&&chkEk6 3&&chkEk6 4&&chkEk6 5
        chkEk0 0&&chkEk0 1&&chkEk0 2&&chkEk0 3&&chkEk0 4&&chkEk0 5=true:=by
    simp only [Bool.and_eq_true] at hok
    intro d1 h1 h5
    have:d1=1\/d1=2\/d1=3\/d1=4\/d1=5:=by omega
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact hok.1.1.1.1
    · exact hok.1.1.1.2
    · exact hok.1.1.2
    · exact hok.1.2
    · exact hok.2
  have h1:=hchk (7 - P0.length) h0_1 h0_5
  simp only [Nat.sub_eq] at h1
  rw [hpp0_eq] at h1;dsimp only at h1
  simp only [Bool.and_eq_true] at h1
  have h2:(match pushPiece 7 (seam8 (enc8 ((Q0.getLast hQ0ne).rotate 7)) ek0) T0 with
      | none=>true
      | some p1 =>
        match pushS5Zeros 4 p1.1 p1.2 with
        | none=>true
        | some p5 =>
          let chkEk6 (ek6:Nat):Bool:=
            let chkD2 (d2:Nat):Bool:=
              sel(Nat.ble (Nat.add (7 - P0.length) d2) 6,
                match pushPiece (Nat.sub 7 d2) (seam8 p5.1 ek6) p5.2 with
                | none=>true
                | some _=>false,
                true)
            chkD2 1&&chkD2 2&&chkD2 3&&chkD2 4&&chkD2 5
          chkEk6 0&&chkEk6 1&&chkEk6 2&&chkEk6 3&&chkEk6 4&&chkEk6 5)=true:=by
    have:ek0=0\/ek0=1\/ek0=2\/ek0=3\/ek0=4\/ek0=5:=by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h1.1.1.1.1.1
    · exact h1.1.1.1.1.2
    · exact h1.1.1.1.2
    · exact h1.1.1.2
    · exact h1.1.2
    · exact h1.2
  rw [hpp1_eq] at h2;dsimp only at h2
  rw [hs4_eq] at h2;dsimp only at h2
  simp only [Bool.and_eq_true] at h2
  have h3:(let chkD2 (d2:Nat):Bool:=
      sel(Nat.ble (Nat.add (7 - P0.length) d2) 6,
        match pushPiece (Nat.sub 7 d2) (seam8 (enc8 ((R5.getLast hR5ne).rotate 7)) ek6) T5 with
        | none=>true | some _=>false,true)
      chkD2 1&&chkD2 2&&chkD2 3&&chkD2 4&&chkD2 5)=true:=by
    have:ek6=0\/ek6=1\/ek6=2\/ek6=3\/ek6=4\/ek6=5:=by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl
    · simpa only [Bool.and_eq_true] using h2.1.1.1.1.1
    · simpa only [Bool.and_eq_true] using h2.1.1.1.1.2
    · simpa only [Bool.and_eq_true] using h2.1.1.1.2
    · simpa only [Bool.and_eq_true] using h2.1.1.2
    · simpa only [Bool.and_eq_true] using h2.1.2
    · simpa only [Bool.and_eq_true] using h2.2
  simp only [Bool.and_eq_true] at h3
  have h4:sel(Nat.ble (Nat.add (7 - P0.length) (7 - P6.length)) 6,
      match pushPiece (Nat.sub 7 (7 - P6.length)) (seam8 (enc8 ((R5.getLast hR5ne).rotate 7)) ek6) T5 with
      | none=>true | some _=>false,true)=true:=by
    have:7 - P6.length=1\/7 - P6.length=2\/7 - P6.length=3\/7 - P6.length=4\/7 - P6.length=5:=by omega
    rcases this with h | h | h | h | h<;>rw [h]
    · exact h3.1.1.1.1
    · exact h3.1.1.1.2
    · exact h3.1.1.2
    · exact h3.1.2
    · exact h3.2
  simp only [Nat.add_eq] at h4
  rw [N8Line1Local.cond_rec,Nat.ble_eq.mpr hle6] at h4
  dsimp only [Bool.cond_true] at h4
  simp only [Nat.sub_eq] at h4
  rw [hpp6_eq] at h4
  cases h4
inductive LocChain (stop:ℕ):List ℕ->List (List ℕ)->ℕ->ℕ->ℕ->List (List (List ℕ))->Prop
  | done {y U sc20 zrun} :
      stop<=sc20->LocChain stop y U sc20 0 zrun []
  | step0 {y U sc20 f zrun ek P rest} :
      ek<6 →
      P=pieceWords (seam8W y ek) 7 →
      (∀ w∈P,∀ u∈U,¬ u ~r w) →
      List.Pairwise (fun a b=>¬ a ~r b) P →
      (1<=zrun->ek=5)->f≠1->zrun<5 →
      LocChain stop ((pieceBlkW (seam8W y ek) 6).rotate 7) (U++P) (sc20+4) 0 (zrun+1) rest →
      LocChain stop y U sc20 f zrun (P::rest)
  | stepPos {y U sc20 f zrun ek d P rest} :
      ek<6->0<d->d<=6 →
      P=pieceWords (seam8W y ek) (7 - d) →
      (∀ w∈P,∀ u∈U,¬ u ~r w) →
      List.Pairwise (fun a b=>¬ a ~r b) P →
      9*d+minNscM1 d<sc20+4 →
      (f=0->(if 2<=zrun then 28 else 26)<sc20/\(d=1->26<sc20+4 - 9)) →
      LocChain stop ((pieceBlkW (seam8W y ek) (6 - d)).rotate 7) (U++P) (sc20+4 - 9*d)
        (if f=0 then (if 2<=d then 2 else 1) else (if 2<=d then 2 else f)) 0 rest →
      LocChain stop y U sc20 f zrun (P::rest)
theorem locChain_weaken {s1 s2:ℕ} {y U sc20 f zrun Ps}
    (hs:s2<=s1) (h:LocChain s1 y U sc20 f zrun Ps):LocChain s2 y U sc20 f zrun Ps:=by
  induction h with
  | done h1=>exact LocChain.done (le_trans hs h1)
  | step0 hek hP hnew hpw hs5 hf1 hz5 _ ih=>exact LocChain.step0 hek hP hnew hpw hs5 hf1 hz5 ih
  | stepPos hek hdpos hd hP hnew hpw hcost hf0 _ ih=>exact LocChain.stepPos hek hdpos hd hP hnew hpw hcost hf0 ih
theorem locChain_mono {stop:ℕ} {y U sc1 sc2 f1 f2 zrun Ps}
    (hsc:sc1<=sc2) (hf:f1=f2\/(f1=1/\f2=2))
    (h:LocChain stop y U sc1 f1 zrun Ps):LocChain stop y U sc2 f2 zrun Ps:=by
  induction h generalizing sc2 f2 with
  | done h62 =>
    have hf0:f2=0:=by rcases hf with rfl | ⟨h1,_⟩;rfl;omega
    subst hf0;exact LocChain.done (by omega)
  | @step0 y U sc1 f1 zrun ek P rest hek hP hnew hpw hs5 hf1 hz5 _ ih =>
    refine LocChain.step0 hek hP hnew hpw hs5 ?_ hz5 (ih (by omega) (Or.inl rfl))
    rcases hf with rfl | ⟨_,rfl⟩<;>omega
  | @stepPos y U sc1 f1 zrun ek d P rest hek hdpos hd hP hnew hpw hcost hf0 _ ih =>
    refine LocChain.stepPos hek hdpos hd hP hnew hpw (by omega) ?_ ?_
    · intro h20
      have h10:f1=0:=by rcases hf with rfl | ⟨_,h2⟩;exact h20;omega
      rcases hf0 h10 with ⟨hza,hd1⟩
      exact ⟨by omega,fun hd1eq=>by have:=hd1 hd1eq;omega⟩
    · apply ih (by omega)
      rcases hf with rfl | ⟨rfl,rfl⟩
      · exact Or.inl rfl
      · by_cases hd2:2<=d
        · simp [hd2]
        · simp [hd2]
theorem locWalk_true (ih:ℕ->List ℕ->ℕ->ℕ->ℕ->Bool)
    (sc20 f zrun:ℕ) (allowD0:Bool) :
    ∀ (m:ℕ) (p:List ℕ) (s:ℕ) (T:List ℕ) (U:List (List ℕ)) (d:ℕ),
      d<m->s+m ≤ 7->PermW 8 p->LInv T U->(∀ u∈U,PermW 8 u) →
      (∀ i<m - d,∀ u∈U,¬ u ~r pieceBlkW p (s+i)) →
      (∀ i<m - d,∀ j<m - d,i<j->¬ pieceBlkW p (s+i) ~r pieceBlkW p (s+j)) →
      (d=0->allowD0=true/\f≠1/\zrun<5) →
      (0<d->9*d+minNscM1 d<sc20+4 ∧
        (f=0->(if 2<=zrun then 28 else 26)<sc20/\(d=1->26<sc20+4 - 9))) →
      (∀ T',LInv T' (U++(List.range (m - d)).map (fun i=>pieceBlkW p (s+i))) →
        (d=0->ih (enc8 ((pieceBlkW p (s+m - 1 - d)).rotate 7)) T' (sc20+4) 0 (zrun+1)=true) ∧
        (0<d->ih (enc8 ((pieceBlkW p (s+m - 1 - d)).rotate 7)) T' (sc20+4 - 9*d)
          (if f=0 then (if 2<=d then 2 else 1) else (if 2<=d then 2 else f)) 0=true)) →
      locWalk ih sc20 f zrun allowD0 m (enc8 (pieceBlkW p s)) T=true:=by
  intro m;induction m with
  | zero=>intro _ _ _ _ _ hd;omega
  | succ k ihM =>
    intro p s T U d hd hsk hp hT hU hnew hpw h0cond hposcond hih
    have hps:=permW_pieceBlkW hp (by omega:s<7)
    have hlm:=lmem_false_of_new hT hU hps (hnew 0 (by omega))
    have hstep:locWalk ih sc20 f zrun allowD0 (k+1) (enc8 (pieceBlkW p s)) T =
        ((sel(Nat.beq k 0,
            sel(allowD0,sel(Nat.beq f 1,false,
              sel(Nat.ble 5 zrun,false,ih (exc8 (enc8 (pieceBlkW p s))) (rot7 (enc8 (pieceBlkW p s))::T) (Nat.add sc20 4) 0 (Nat.add zrun 1))),false),
            let cost:=Nat.mul 9 k
            sel(Nat.ble (Nat.add sc20 4) (Nat.add cost (minNscM1 k)),false,
              let nsc:=Nat.sub (Nat.add sc20 4) cost
              sel(Nat.beq f 0,
                sel(Nat.ble sc20 (sel(Nat.ble 2 zrun,28,26)),false,
                  sel(Nat.beq k 1,
                    sel(Nat.ble nsc 26,false,ih (exc8 (enc8 (pieceBlkW p s))) (rot7 (enc8 (pieceBlkW p s))::T) nsc 1 0),
                    ih (exc8 (enc8 (pieceBlkW p s))) (rot7 (enc8 (pieceBlkW p s))::T) nsc 2 0)),
                ih (exc8 (enc8 (pieceBlkW p s))) (rot7 (enc8 (pieceBlkW p s))::T) nsc (sel(Nat.ble 2 k,2,f)) 0)))) ||
          locWalk ih sc20 f zrun allowD0 k (doorc8 (exc8 (enc8 (pieceBlkW p s)))) (rot7 (enc8 (pieceBlkW p s))::T)):=by
      change sel(lmem (rot7 (enc8 (pieceBlkW p s))) T,false,_)=_
      rw [N8Line1Local.cond_rec,hlm];rfl
    rw [hstep,exc8_enc8 hps]
    by_cases hdk:d=k
    · subst d
      rw [Bool.or_eq_true];left
      have hT1:LInv (rot7 (enc8 (pieceBlkW p s))::T) (U++(List.range (k+1 - k)).map (fun i=>pieceBlkW p (s+i))):=by
        simpa [show k+1 - k=1 by omega] using linv_cons hT (pieceBlkW p s)
      have hs_eq:s+(k+1) - 1 - k=s:=by omega
      cases k with
      | zero =>
        rcases h0cond rfl with ⟨ha0,hf1,hz5⟩
        rw [N8Line1Local.cond_rec];simp only [Nat.beq_refl,Bool.cond_true]
        rw [N8Line1Local.cond_rec,ha0];dsimp only [Bool.cond_true]
        rw [N8Line1Local.cond_rec,beq_false_ne hf1];dsimp only [Bool.cond_false]
        rw [N8Line1Local.cond_rec,ble_eq_false_of_lt hz5];dsimp only [Bool.cond_false]
        have:=(hih _ hT1).1 rfl;rwa [hs_eq] at this
      | succ k' =>
        rcases hposcond (by omega) with ⟨hcost,hf0⟩
        rw [N8Line1Local.cond_rec,beq_false_ne (by omega:k'+1≠0)];dsimp only [Bool.cond_false]
        rw [N8Line1Local.cond_rec,ble_eq_false_of_lt (by simpa [Nat.add_eq,Nat.mul_eq] using hcost)]
        dsimp only [Bool.cond_false]
        have hret:=(hih _ hT1).2 (by omega)
        rw [hs_eq] at hret
        rw [N8Line1Local.cond_rec]
        by_cases hfzero:f=0
        · subst hfzero
          simp only [Nat.beq_refl,Bool.cond_true]
          rcases hf0 rfl with ⟨hza,hd1⟩
          have hz_eq:(sel(Nat.ble 2 zrun,28,26))=if 2<=zrun then 28 else 26:=by
            rw [N8Line1Local.cond_rec]
            by_cases h2:2<=zrun
            · rw [Nat.ble_eq.mpr h2];simp [h2]
            · rw [ble_eq_false_of_lt (by omega)];simp [h2]
          rw [N8Line1Local.cond_rec,hz_eq,ble_eq_false_of_lt hza];dsimp only [Bool.cond_false]
          rw [N8Line1Local.cond_rec]
          by_cases hk1:k'+1=1
          · rw [hk1];simp only [Nat.beq_refl,Bool.cond_true]
            have h26:=hd1 hk1
            rw [N8Line1Local.cond_rec,ble_eq_false_of_lt (by simpa [Nat.add_eq,Nat.sub_eq,Nat.mul_eq] using h26)]
            dsimp only [Bool.cond_false]
            simpa [hk1,Nat.add_eq,Nat.sub_eq,Nat.mul_eq] using hret
          · rw [beq_false_ne hk1];dsimp only [Bool.cond_false]
            simpa [show 2<=k'+1 by omega,Nat.add_eq,Nat.sub_eq,Nat.mul_eq] using hret
        · rw [beq_false_ne hfzero];dsimp only [Bool.cond_false]
          have hsel:(sel(Nat.ble 2 (k'+1),2,f))=if 2<=k'+1 then 2 else f:=by
            rw [N8Line1Local.cond_rec]
            by_cases h2:2<=k'+1
            · rw [Nat.ble_eq.mpr h2];simp [h2]
            · rw [ble_eq_false_of_lt (by omega)];simp [h2]
          rw [hsel]
          simpa [hfzero,Nat.add_eq,Nat.sub_eq,Nat.mul_eq] using hret
    · rw [Bool.or_eq_true];right
      rw [doorc8_enc8 (hps.rotate 7)]
      have hnext:doorW ((pieceBlkW p s).rotate 7)=pieceBlkW p (s+1):=rfl
      rw [hnext]
      have hU':∀ u∈U++[pieceBlkW p s],PermW 8 u:=by
        intro u hu;rcases List.mem_append.mp hu with h | h
        · exact hU u h
        · rw [List.mem_singleton.mp h];exact hps
      have hnew':∀ i<k - d,∀ u∈U++[pieceBlkW p s],¬ u ~r pieceBlkW p (s+1+i):=by
        intro i hi u hu
        rcases List.mem_append.mp hu with h | h
        · rw [show s+1+i=s+(i+1) by omega];exact hnew (i+1) (by omega) u h
        · rw [List.mem_singleton.mp h,show s+1+i=s+(i+1) by omega]
          exact hpw 0 (by omega) (i+1) (by omega) (by omega)
      have hpw':∀ i<k - d,∀ j<k - d,i<j->¬ pieceBlkW p (s+1+i) ~r pieceBlkW p (s+1+j):=by
        intro i hi j hj hij
        rw [show s+1+i=s+(i+1) by omega,show s+1+j=s+(j+1) by omega]
        exact hpw (i+1) (by omega) (j+1) (by omega) (by omega)
      refine ihM p (s+1) (rot7 (enc8 (pieceBlkW p s))::T) (U++[pieceBlkW p s]) d (by omega) (by omega)
        hp (linv_cons hT (pieceBlkW p s)) hU' hnew' hpw' h0cond hposcond ?_
      intro T' hT'
      have hT'':LInv T' (U++(List.range (k+1 - d)).map (fun i=>pieceBlkW p (s+i))):=by
        refine linv_mono hT' (fun u hu=>?_)
        rw [List.append_assoc] at hu
        rcases List.mem_append.mp hu with h | h
        · exact List.mem_append_left _ h
        · apply List.mem_append_right
          rw [show k+1 - d=(k - d)+1 by omega,range_succ_cons]
          simp only [List.map_cons,Nat.add_zero,List.singleton_append,List.mem_cons] at h ⊢
          rcases h with rfl | h2
          · exact Or.inl rfl
          · right;rcases List.mem_map.mp h2 with ⟨i,hi,rfl⟩
            rw [List.map_map]
            exact List.mem_map.mpr ⟨i,hi,by dsimp only [Function.comp_def];congr 1;omega⟩
      have hseq:s+1+k - 1 - d=s+(k+1) - 1 - d:=by omega
      rw [hseq];exact hih T' hT''
theorem locDfs_complete :
    ∀ (fuel:ℕ) {y:List ℕ} {U:List (List ℕ)} {T:List ℕ} {sc20 f zrun:ℕ} {Ps:List (List (List ℕ))},
      PermW 8 y->(∀ u∈U,PermW 8 u)->LInv T U →
      (1<=zrun->f=0) →
      LocChain 62 y U sc20 f zrun Ps →
      locDfs fuel (enc8 y) T sc20 f zrun=true
  | 0,_,_,_,_,_,_,_,_,_,_,_,_=>rfl
  | fuel+1,y,U,T,sc20,f,zrun,Ps,hy,hU,hT,hzf,hloc=>by
    change sel(Nat.beq f 0&&Nat.ble 62 sc20,true,_)=true
    rw [N8Line1Local.cond_rec]
    cases hdone:(Nat.beq f 0&&Nat.ble 62 sc20) with
    | true=>rfl
    | false =>
      dsimp only [Bool.cond_false]
      cases hloc with
      | done h62 =>
        have:(Nat.beq 0 0&&Nat.ble 62 sc20)=true:=by simp [Nat.ble_eq.mpr h62]
        rw [this] at hdone;cases hdone
      | @step0 _ _ _ _ _ ek P rest hek hP hnew hpw hs5 hf1 hz5 hnext =>
        have hpW:=permW_seam8W hy ek
        have hP_perm:∀ w∈P,PermW 8 w:=by
          intro w hw;rw [hP] at hw
          rcases List.mem_map.mp hw with ⟨i,hi,rfl⟩
          exact permW_pieceBlkW hpW (by have:=List.mem_range.mp hi;omega)
        have hU':∀ u∈U++P,PermW 8 u:=fun u hu=>by
          rcases List.mem_append.mp hu with h | h;exact hU u h;exact hP_perm u h
        have hwalk:∀ (a0:Bool),a0=true →
            locWalk (locDfs fuel) sc20 f zrun a0 7 (seam8 (enc8 y) ek) T=true:=by
          intro a0 ha0
          rw [seam8_enc8 hy ek]
          have hnew':∀ i<7 - 0,∀ u∈U,¬ u ~r pieceBlkW (seam8W y ek) (0+i):=fun i hi u hu=>by
            simpa using hnew _ (hP▸List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩) u hu
          have hpw':∀ i<7 - 0,∀ j<7 - 0,i<j →
              ¬ pieceBlkW (seam8W y ek) (0+i) ~r pieceBlkW (seam8W y ek) (0+j):=by
            intro i hi j hj hij
            have:=List.pairwise_iff_getElem.mp (hP▸hpw) i j
              (by simp [pieceWords];omega) (by simp [pieceWords];omega) hij
            simpa [pieceWords] using this
          refine locWalk_true (locDfs fuel) sc20 f zrun a0 7 (seam8W y ek) 0 T U 0 (by omega) (by omega)
            hpW hT hU hnew' hpw' (fun _=>⟨ha0,hf1,hz5⟩) (fun h=>by omega) ?_
          intro T' hT'
          have hT'':LInv T' (U++P):=by simpa [hP,pieceWords] using hT'
          refine ⟨fun _=>?_,fun h=>by omega⟩
          exact locDfs_complete fuel ((permW_pieceBlkW hpW (by omega)).rotate 7) hU' hT'' (fun _=>rfl) hnext
        rw [N8Line1Local.cond_rec]
        cases hskip:(Nat.ble 1 zrun&&Nat.ble sc20 (sel(Nat.ble 2 zrun,28,26))) with
        | true =>
          dsimp only [Bool.cond_true]
          simp only [Bool.and_eq_true] at hskip
          have hek5:ek=5:=hs5 (Nat.le_of_ble_eq_true hskip.1)
          subst hek5
          exact hwalk true rfl
        | false =>
          dsimp only [Bool.cond_false]
          change (locWalk (locDfs fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 0) T ||
            locWalk (locDfs fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 1) T ||
            locWalk (locDfs fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 2) T ||
            locWalk (locDfs fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 3) T ||
            locWalk (locDfs fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 4) T ||
            locWalk (locDfs fuel) sc20 f zrun true 7 (seam8 (enc8 y) 5) T)=true
          have hcase:ek=0\/ek=1\/ek=2\/ek=3\/ek=4\/ek=5:=by omega
          rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
          · have ha0:Nat.beq zrun 0=true:=by
              have:zrun=0:=by by_contra hne;have:=hs5 (by omega);omega
              rw [this];rfl
            rw [hwalk _ ha0];simp
          · have ha0:Nat.beq zrun 0=true:=by
              have:zrun=0:=by by_contra hne;have:=hs5 (by omega);omega
              rw [this];rfl
            rw [hwalk _ ha0];simp
          · have ha0:Nat.beq zrun 0=true:=by
              have:zrun=0:=by by_contra hne;have:=hs5 (by omega);omega
              rw [this];rfl
            rw [hwalk _ ha0];simp
          · have ha0:Nat.beq zrun 0=true:=by
              have:zrun=0:=by by_contra hne;have:=hs5 (by omega);omega
              rw [this];rfl
            rw [hwalk _ ha0];simp
          · have ha0:Nat.beq zrun 0=true:=by
              have:zrun=0:=by by_contra hne;have:=hs5 (by omega);omega
              rw [this];rfl
            rw [hwalk _ ha0];simp
          · rw [hwalk true rfl];simp
      | @stepPos _ _ _ _ _ ek d P rest hek hdpos hd hP hnew hpw hcost hf0 hnext =>
        have hpW:=permW_seam8W hy ek
        have hP_perm:∀ w∈P,PermW 8 w:=by
          intro w hw;rw [hP] at hw
          rcases List.mem_map.mp hw with ⟨i,hi,rfl⟩
          exact permW_pieceBlkW hpW (by have:=List.mem_range.mp hi;omega)
        have hU':∀ u∈U++P,PermW 8 u:=fun u hu=>by
          rcases List.mem_append.mp hu with h | h;exact hU u h;exact hP_perm u h
        have hwalk:∀ (a0:Bool),locWalk (locDfs fuel) sc20 f zrun a0 7 (seam8 (enc8 y) ek) T=true:=by
          intro a0
          rw [seam8_enc8 hy ek]
          have hnew':∀ i<7 - d,∀ u∈U,¬ u ~r pieceBlkW (seam8W y ek) (0+i):=fun i hi u hu=>by
            simpa using hnew _ (hP▸List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩) u hu
          have hpw':∀ i<7 - d,∀ j<7 - d,i<j →
              ¬ pieceBlkW (seam8W y ek) (0+i) ~r pieceBlkW (seam8W y ek) (0+j):=by
            intro i hi j hj hij
            have:=List.pairwise_iff_getElem.mp (hP▸hpw) i j
              (by simp [pieceWords];omega) (by simp [pieceWords];omega) hij
            simpa [pieceWords] using this
          refine locWalk_true (locDfs fuel) sc20 f zrun a0 7 (seam8W y ek) 0 T U d (by omega) (by omega)
            hpW hT hU hnew' hpw' (fun h=>by omega) (fun _=>⟨hcost,hf0⟩) ?_
          intro T' hT'
          have hT'':LInv T' (U++P):=by simpa [hP,pieceWords] using hT'
          refine ⟨fun h=>by omega,fun _=>?_⟩
          have h6:0+7 - 1 - d=6 - d:=by omega
          rw [h6]
          exact locDfs_complete fuel ((permW_pieceBlkW hpW (by omega)).rotate 7) hU' hT'' (fun h=>by omega) hnext
        rw [N8Line1Local.cond_rec]
        cases hskip:(Nat.ble 1 zrun&&Nat.ble sc20 (sel(Nat.ble 2 zrun,28,26))) with
        | true =>
          simp only [Bool.and_eq_true] at hskip
          have hz1:1<=zrun:=Nat.le_of_ble_eq_true hskip.1
          have hscle:sc20<=if 2<=zrun then 28 else 26:=by
            have:=Nat.le_of_ble_eq_true hskip.2
            rw [N8Line1Local.cond_rec] at this
            by_cases h2:2<=zrun
            · rw [Nat.ble_eq.mpr h2] at this;simpa [h2] using this
            · rw [ble_eq_false_of_lt (by omega)] at this;simpa [h2] using this
          have hlt:=(hf0 (hzf hz1)).1
          omega
        | false =>
          dsimp only [Bool.cond_false]
          change (locWalk (locDfs fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 0) T ||
            locWalk (locDfs fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 1) T ||
            locWalk (locDfs fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 2) T ||
            locWalk (locDfs fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 3) T ||
            locWalk (locDfs fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 4) T ||
            locWalk (locDfs fuel) sc20 f zrun true 7 (seam8 (enc8 y) 5) T)=true
          have hcase:ek=0\/ek=1\/ek=2\/ek=3\/ek=4\/ek=5:=by omega
          rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl<;>(rw [hwalk _];simp)
theorem checkKeyRange_at:∀ cnt start k,
    checkKeyRange start cnt=true->start<=k->k<start+cnt->checkKey k=true
  | 0,_,_,_,h1,h2=>by omega
  | cnt+1,start,k,h,h1,h2=>by
    change (checkKey start&&checkKeyRange (start+1) cnt)=true at h
    simp only [Bool.and_eq_true] at h
    by_cases he:k=start
    · subst he;exact h.1
    · exact checkKeyRange_at cnt (start+1) k h.2 (by omega) (by omega)
theorem checkKey_ok {k:ℕ} (hk:k<150):checkKey k=true:=by
  by_cases h50:k<50
  · exact checkKeyRange_at 50 0 k locTable_ok_0 (by omega) (by omega)
  · by_cases h100:k<100
    · exact checkKeyRange_at 50 50 k locTable_ok_1 (by omega) (by omega)
    · exact checkKeyRange_at 50 100 k locTable_ok_2 (by omega) (by omega)
def SeedMatch (pz pd z:ℕ) (y:List ℕ) (U:List (List ℕ)):Prop:=
  ∃ u0 T,PermW 8 u0 ∧
    seedState pz pd z=some (enc8 (y.map (relab u0)),T) ∧
    LInv T (U.map (List.map (relab u0)))
theorem seedMatch_mono {pz pd z:ℕ} {y:List ℕ} {U1 U2:List (List ℕ)}
    (h:SeedMatch pz pd z y U1) (hsub:∀ u∈U1,u∈U2):SeedMatch pz pd z y U2:=by
  rcases h with ⟨u0,T,hu0,hss,hT⟩
  exact ⟨u0,T,hu0,hss,linv_mono hT (fun w hw=>by
    rcases List.mem_map.mp hw with ⟨u,hu,rfl⟩;exact List.mem_map.mpr ⟨u,hsub u hu,rfl⟩)⟩
theorem locChain_relabel {stop:ℕ} {u0 y:List ℕ} {U:List (List ℕ)} {sc20 f zrun:ℕ} {Ps:List (List (List ℕ))}
    (hu0:PermW 8 u0) (hy:PermW 8 y) (hU:∀ u∈U,PermW 8 u)
    (h:LocChain stop y U sc20 f zrun Ps) :
    LocChain stop (y.map (relab u0)) (U.map (List.map (relab u0))) sc20 f zrun (relabChain u0 Ps):=by
  induction h with
  | done h62=>exact LocChain.done h62
  | @step0 y U sc20 f zrun ek P rest hek hP hnew hpw hs5 hf1 hz5 _ ih =>
    have hpW:=permW_seam8W hy ek
    have hP_perm:∀ w∈P,PermW 8 w:=fun w hw=>by
      rw [hP] at hw;rcases List.mem_map.mp hw with ⟨i,hi,rfl⟩
      exact permW_pieceBlkW hpW (by have:=List.mem_range.mp hi;omega)
    have hU':∀ u∈U++P,PermW 8 u:=fun u hu=>by
      rcases List.mem_append.mp hu with h | h;exact hU u h;exact hP_perm u h
    have hPr:P.map (List.map (relab u0))=pieceWords (seam8W (y.map (relab u0)) ek) 7:=by
      rw [hP];unfold pieceWords;rw [List.map_map]
      apply List.map_congr_left;intro i hi;dsimp only [Function.comp_def]
      rw [map_pieceBlkW _ _ hpW.2.1 i (by have:=List.mem_range.mp hi;omega),map_seam8W _ _ hy.2.1 ek]
    have hnewR:∀ w∈P.map (List.map (relab u0)),∀ u∈U.map (List.map (relab u0)),¬ u ~r w:=by
      intro w hw u hu
      rcases List.mem_map.mp hw with ⟨w0,hw0,rfl⟩
      rcases List.mem_map.mp hu with ⟨u1,hu1,rfl⟩
      exact not_isRotated_map_relab hu0 (hU u1 hu1) (hP_perm w0 hw0) (hnew w0 hw0 u1 hu1)
    have hpwR:List.Pairwise (fun a b=>¬ a ~r b) (P.map (List.map (relab u0))):=by
      rw [List.pairwise_map]
      exact hpw.imp_of_mem (fun {a b} ha hb hnr=>not_isRotated_map_relab hu0 (hP_perm a ha) (hP_perm b hb) hnr)
    have hnext:=ih ((permW_pieceBlkW hpW (by omega)).rotate 7) hU'
    rw [List.map_append,List.map_rotate,map_pieceBlkW _ _ hpW.2.1 6 (by omega),map_seam8W _ _ hy.2.1 ek] at hnext
    exact LocChain.step0 hek hPr hnewR hpwR hs5 hf1 hz5 hnext
  | @stepPos y U sc20 f zrun ek d P rest hek hdpos hd hP hnew hpw hcost hf0 _ ih =>
    have hpW:=permW_seam8W hy ek
    have hP_perm:∀ w∈P,PermW 8 w:=fun w hw=>by
      rw [hP] at hw;rcases List.mem_map.mp hw with ⟨i,hi,rfl⟩
      exact permW_pieceBlkW hpW (by have:=List.mem_range.mp hi;omega)
    have hU':∀ u∈U++P,PermW 8 u:=fun u hu=>by
      rcases List.mem_append.mp hu with h | h;exact hU u h;exact hP_perm u h
    have hPr:P.map (List.map (relab u0))=pieceWords (seam8W (y.map (relab u0)) ek) (7 - d):=by
      rw [hP];unfold pieceWords;rw [List.map_map]
      apply List.map_congr_left;intro i hi;dsimp only [Function.comp_def]
      rw [map_pieceBlkW _ _ hpW.2.1 i (by have:=List.mem_range.mp hi;omega),map_seam8W _ _ hy.2.1 ek]
    have hnewR:∀ w∈P.map (List.map (relab u0)),∀ u∈U.map (List.map (relab u0)),¬ u ~r w:=by
      intro w hw u hu
      rcases List.mem_map.mp hw with ⟨w0,hw0,rfl⟩
      rcases List.mem_map.mp hu with ⟨u1,hu1,rfl⟩
      exact not_isRotated_map_relab hu0 (hU u1 hu1) (hP_perm w0 hw0) (hnew w0 hw0 u1 hu1)
    have hpwR:List.Pairwise (fun a b=>¬ a ~r b) (P.map (List.map (relab u0))):=by
      rw [List.pairwise_map]
      exact hpw.imp_of_mem (fun {a b} ha hb hnr=>not_isRotated_map_relab hu0 (hP_perm a ha) (hP_perm b hb) hnr)
    have hnext:=ih ((permW_pieceBlkW hpW (by omega)).rotate 7) hU'
    rw [List.map_append,List.map_rotate,map_pieceBlkW _ _ hpW.2.1 (6 - d) (by omega),map_seam8W _ _ hy.2.1 ek] at hnext
    exact LocChain.stepPos hek hdpos hd hPr hnewR hpwR hcost hf0 hnext
theorem seam8W_inj {y:List ℕ} (hy:PermW 8 y) {ek1 ek2:ℕ}
    (h1:ek1<6) (h2:ek2<6) (heq:seam8W y ek1=seam8W y ek2):ek1=ek2:=by
  rcases permW8_decomp hy with ⟨b0,b1,b2,b3,b4,b5,b6,b7,_,_,_,_,_,_,_,_,rfl,hnd,_⟩
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at hnd
  rcases hnd with ⟨⟨n01,n02,_⟩,⟨n12,_⟩,_⟩
  have h1':ek1=0\/ek1=1\/ek1=2\/ek1=3\/ek1=4\/ek1=5:=by omega
  have h2':ek2=0\/ek2=1\/ek2=2\/ek2=3\/ek2=4\/ek2=5:=by omega
  rcases h1' with rfl | rfl | rfl | rfl | rfl | rfl<;>rcases h2' with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | rfl
    | (simp only [seam8W,List.cons.injEq,Nat.add_right_cancel_iff] at heq
       rcases heq with ⟨_,_,_,_,_,h5,h6,_,_⟩
       first
         | exact absurd h5 n01 | exact absurd h5 n02 | exact absurd h5 n12
         | exact absurd h5.symm n01 | exact absurd h5.symm n02 | exact absurd h5.symm n12
         | exact absurd h6 n01 | exact absurd h6 n02 | exact absurd h6 n12
         | exact absurd h6.symm n01 | exact absurd h6.symm n02 | exact absurd h6.symm n12)
theorem locMinPack_sound {pz pd z ek d sc20 f:ℕ} {y:List ℕ} {U:List (List ℕ)} {P:List (List ℕ)} {rest:List (List (List ℕ))}
    (hpz:pz<=4) (hpd1:1<=pd) (hpd6:pd<=6) (hz:z<=4) (hek:ek<6) (hd:d<=6)
    (hf:(z=0->f=1\/f=2)/\(1<=z->f=0))
    (hy:PermW 8 y) (hU:∀ u∈U,PermW 8 u)
    (hseed:SeedMatch pz pd z y U)
    (hloc:LocChain 62 y U sc20 f z (P::rest))
    (hP:P=pieceWords (seam8W y ek) (7 - d)) :
    Nat.land (Nat.shiftRight (locMinPack (pz*30+(pd - 1)*5+z)) (7*(7*ek+d))) 127<=sc20:=by
  by_contra hlt
  have hkey_lt:pz*30+(pd - 1)*5+z<150:=by omega
  have hck:=checkKey_ok hkey_lt
  unfold checkKey at hck;dsimp only at hck
  have hdiv:Nat.div (pz*30+(pd - 1)*5+z) 30=pz:=
    show (pz*30+(pd - 1)*5+z) / 30=pz by omega
  have hmod:Nat.mod (pz*30+(pd - 1)*5+z) 30=(pd - 1)*5+z:=
    show (pz*30+(pd - 1)*5+z)%30=(pd - 1)*5+z by omega
  have hpd_eq:Nat.add (Nat.div ((pd - 1)*5+z) 5) 1=pd:=
    show ((pd - 1)*5+z) / 5+1=pd by omega
  have hz_eq:Nat.mod ((pd - 1)*5+z) 5=z:=
    show ((pd - 1)*5+z)%5=z by omega
  rw [hdiv,hmod,hpd_eq,hz_eq] at hck
  rcases hseed with ⟨u0,T,hu0,hss,hT⟩
  rw [hss] at hck;dsimp only at hck
  set thr:=Nat.land (Nat.shiftRight (locMinPack (pz*30+(pd - 1)*5+z)) (7*(7*ek+d))) 127
  have hthr_pos:0<thr:=by omega
  obtain ⟨sc_thr,hthr_eq⟩:∃ sc_thr,thr=sc_thr+1:=⟨thr - 1,by omega⟩
  have hsc_le:sc20<=sc_thr:=by omega
  have hdead:checkOneMoveDead (enc8 (y.map (relab u0))) T (sel(Nat.beq z 0,2,0)) z ek d (sc_thr+1)=true:=by
    rw [←hthr_eq]
    unfold checkAllMoves at hck
    simp only [Bool.and_eq_true] at hck
    have hEk :
        (let c:=fun d =>
          checkOneMoveDead (enc8 (y.map (relab u0))) T (sel(Nat.beq z 0,2,0)) z ek d
            (Nat.land (Nat.shiftRight (locMinPack (pz*30+(pd - 1)*5+z)) (Nat.mul 7 (Nat.add (Nat.mul 7 ek) d))) 127)
        c 0&&c 1&&c 2&&c 3&&c 4&&c 5&&c 6)=true:=by
      have:ek=0\/ek=1\/ek=2\/ek=3\/ek=4\/ek=5:=by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [Bool.and_eq_true] using hck.1.1.1.1.1
      · simpa only [Bool.and_eq_true] using hck.1.1.1.1.2
      · simpa only [Bool.and_eq_true] using hck.1.1.1.2
      · simpa only [Bool.and_eq_true] using hck.1.1.2
      · simpa only [Bool.and_eq_true] using hck.1.2
      · simpa only [Bool.and_eq_true] using hck.2
    simp only [Bool.and_eq_true] at hEk
    have:d=0\/d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hEk.1.1.1.1.1.1
    · exact hEk.1.1.1.1.1.2
    · exact hEk.1.1.1.1.2
    · exact hEk.1.1.1.2
    · exact hEk.1.1.2
    · exact hEk.1.2
    · exact hEk.2
  set f_tbl:=sel(Nat.beq z 0,2,0)
  have hf_rel:f=f_tbl\/(f=1/\f_tbl=2):=by
    by_cases hz0:z=0
    · have hft:f_tbl=2:=by dsimp only [f_tbl];rw [hz0];rfl
      rw [hft];rcases hf.1 hz0 with rfl | rfl;exact Or.inr ⟨rfl,rfl⟩;exact Or.inl rfl
    · have hft:f_tbl=0:=by dsimp only [f_tbl];rw [N8Line1Local.cond_rec,beq_false_ne hz0];rfl
      rw [hft,hf.2 (by omega)];exact Or.inl rfl
  have hloc':=locChain_relabel hu0 hy hU (locChain_mono hsc_le hf_rel hloc)
  have hP'_eq:P.map (List.map (relab u0))=pieceWords (seam8W (y.map (relab u0)) ek) (7 - d):=by
    rw [hP];unfold pieceWords;rw [List.map_map]
    apply List.map_congr_left;intro i hi;dsimp only [Function.comp_def]
    rw [map_pieceBlkW _ _ (permW_seam8W hy ek).2.1 i (by have:=List.mem_range.mp hi;omega),map_seam8W _ _ hy.2.1 ek]
  have hyr:=hu0.map_relab hy
  have hUr:∀ u∈U.map (List.map (relab u0)),PermW 8 u:=fun u hu=>by
    rcases List.mem_map.mp hu with ⟨u1,hu1,rfl⟩;exact hu0.map_relab (hU u1 hu1)
  have hek_inj:∀ ek'<6,seam8W (y.map (relab u0)) ek'=seam8W (y.map (relab u0)) ek->ek'=ek:=
    fun ek' hek' hhd_eq=>seam8W_inj hyr hek' hek hhd_eq
  generalize hft_def:f_tbl=ft at hdead hloc'
  cases hloc' with
  | @step0 _ _ _ _ _ ek' _ rest' hek' hP' hnew' hpw' hs5 hf1 hz5 hnext =>
    have hd_eq:d=0:=by
      have hlen:=congrArg List.length (hP'.symm.trans hP'_eq)
      simp [pieceWords] at hlen;omega
    subst hd_eq
    have hek_eq:ek'=ek:=hek_inj ek' hek' (by
      have h1:=congrArg (fun l=>l.headD []) (hP'.symm.trans hP'_eq)
      simpa [pieceWords,range_succ_cons,pieceBlkW] using h1)
    subst ek'
    rcases pushPiece_complete (k:=7) (by omega) (by omega) (permW_seam8W hyr ek) hT hUr
      (fun w hw u hu=>hnew' w (hP'▸hw) u hu) (hP'▸hpw') with ⟨T',hpp_eq,hT'⟩
    have hT'':LInv T' (U.map (List.map (relab u0))++P.map (List.map (relab u0))):=hP'▸hT'
    have hU'':∀ u∈U.map (List.map (relab u0))++P.map (List.map (relab u0)),PermW 8 u:=fun u hu=>by
      rcases List.mem_append.mp hu with h | h
      · exact hUr u h
      · rw [hP'] at h;rcases List.mem_map.mp h with ⟨i,hi,rfl⟩
        exact permW_pieceBlkW (permW_seam8W hyr ek) (by have:=List.mem_range.mp hi;omega)
    unfold checkOneMoveDead at hdead
    rw [seam8_enc8 hyr ek] at hdead
    change (match pushPiece 7 (enc8 (seam8W (y.map (relab u0)) ek)) T with | none=>true | some p=>_)=true at hdead
    rw [hpp_eq] at hdead;dsimp only at hdead
    rw [N8Line1Local.cond_rec] at hdead
    simp only [Nat.beq_refl,Bool.cond_true] at hdead
    have hbad1:(Nat.ble 1 z&&!(Nat.beq ek 5))=false:=by
      cases h1z:Nat.ble 1 z with
      | false=>rfl
      | true=>rw [hs5 (Nat.le_of_ble_eq_true h1z)];rfl
    rw [N8Line1Local.cond_rec,hbad1] at hdead;dsimp only [Bool.cond_false] at hdead
    rw [N8Line1Local.cond_rec,beq_false_ne hf1] at hdead;dsimp only [Bool.cond_false] at hdead
    rw [N8Line1Local.cond_rec,ble_eq_false_of_lt hz5] at hdead;dsimp only [Bool.cond_false] at hdead
    have hdfs:=locDfs_complete 14 ((permW_pieceBlkW (permW_seam8W hyr ek) (by omega)).rotate 7) hU'' hT'' (fun _=>rfl) hnext
    rw [hdfs] at hdead;cases hdead
  | @stepPos _ _ _ _ _ ek' d' _ rest' hek' hd'pos hd' hP' hnew' hpw' hcost hf0 hnext =>
    have hd_eq:d'=d:=by
      have hlen:=congrArg List.length (hP'.symm.trans hP'_eq)
      simp [pieceWords] at hlen;omega
    subst d'
    have hek_eq:ek'=ek:=hek_inj ek' hek' (by
      have h1:=congrArg (fun l=>l.headD []) (hP'.symm.trans hP'_eq)
      cases hm:7 - d with
      | zero=>omega
      | succ m=>rw [hm] at h1;simpa [pieceWords,range_succ_cons,pieceBlkW] using h1)
    subst ek'
    rcases pushPiece_complete (k:=7 - d) (by omega) (by omega) (permW_seam8W hyr ek) hT hUr
      (fun w hw u hu=>hnew' w (hP'▸hw) u hu) (hP'▸hpw') with ⟨T',hpp_eq,hT'⟩
    have hT'':LInv T' (U.map (List.map (relab u0))++P.map (List.map (relab u0))):=hP'▸hT'
    have hU'':∀ u∈U.map (List.map (relab u0))++P.map (List.map (relab u0)),PermW 8 u:=fun u hu=>by
      rcases List.mem_append.mp hu with h | h
      · exact hUr u h
      · rw [hP'] at h;rcases List.mem_map.mp h with ⟨i,hi,rfl⟩
        exact permW_pieceBlkW (permW_seam8W hyr ek) (by have:=List.mem_range.mp hi;omega)
    unfold checkOneMoveDead at hdead
    rw [seam8_enc8 hyr ek] at hdead
    simp only [Nat.sub_eq] at hdead
    rw [hpp_eq] at hdead;dsimp only at hdead
    rw [N8Line1Local.cond_rec,beq_false_ne (by omega:d≠0)] at hdead;dsimp only [Bool.cond_false] at hdead
    rw [N8Line1Local.cond_rec,ble_eq_false_of_lt (by simpa [Nat.add_eq,Nat.mul_eq] using hcost)] at hdead
    dsimp only [Bool.cond_false] at hdead
    rw [show 7 - d - 1=6 - d by omega] at hdead
    have hdfs:=locDfs_complete 14 ((permW_pieceBlkW (permW_seam8W hyr ek) (by omega)).rotate 7) hU'' hT'' (fun h=>by omega) hnext
    rw [N8Line1Local.cond_rec] at hdead
    by_cases hft0:ft=0
    · rw [hft0] at hdead hnext hdfs
      simp only [Nat.beq_refl,Bool.cond_true] at hdead
      rcases hf0 hft0 with ⟨hza,hd1⟩
      have hz_eq:(sel(Nat.ble 2 z,28,26))=if 2<=z then 28 else 26:=by
        rw [N8Line1Local.cond_rec]
        by_cases h2:2<=z
        · rw [Nat.ble_eq.mpr h2];simp [h2]
        · rw [ble_eq_false_of_lt (by omega)];simp [h2]
      rw [N8Line1Local.cond_rec,hz_eq,ble_eq_false_of_lt hza] at hdead;dsimp only [Bool.cond_false] at hdead
      rw [N8Line1Local.cond_rec] at hdead
      by_cases hdeq1:d=1
      · subst hdeq1
        simp only [Nat.beq_refl,Bool.cond_true] at hdead
        have h26:=hd1 rfl
        rw [N8Line1Local.cond_rec,ble_eq_false_of_lt (by simpa [Nat.add_eq,Nat.sub_eq,Nat.mul_eq] using h26)] at hdead
        dsimp only [Bool.cond_false] at hdead
        simp only [show ¬ (2:ℕ)<=1 by omega,↓reduceIte] at hdfs
        change !locDfs 14 _ T' (sc_thr+4 - 9*1) 1 0=true at hdead
        rw [hdfs] at hdead;cases hdead
      · rw [beq_false_ne hdeq1] at hdead;dsimp only [Bool.cond_false] at hdead
        simp only [show 2<=d by omega,↓reduceIte] at hdfs
        change !locDfs 14 _ T' (sc_thr+4 - 9*d) 2 0=true at hdead
        rw [hdfs] at hdead;cases hdead
    · rw [beq_false_ne hft0] at hdead;dsimp only [Bool.cond_false] at hdead
      have hsel:(sel(Nat.ble 2 d,2,ft))=if 2<=d then 2 else ft:=by
        rw [N8Line1Local.cond_rec]
        by_cases h2:2<=d
        · rw [Nat.ble_eq.mpr h2];simp [h2]
        · rw [ble_eq_false_of_lt (by omega)];simp [h2]
      rw [hsel] at hdead
      simp only [hft0,↓reduceIte] at hdfs
      change !locDfs 14 _ T' (sc_thr+4 - 9*d) (if 2<=d then 2 else ft) 0=true at hdead
      rw [hdfs] at hdead;cases hdead
theorem locDfs56_complete :
    ∀ (fuel:ℕ) {y:List ℕ} {U:List (List ℕ)} {T:List ℕ} {sc20 f zrun:ℕ} {Ps:List (List (List ℕ))},
      PermW 8 y->(∀ u∈U,PermW 8 u)->LInv T U →
      (1<=zrun->f=0) →
      LocChain 56 y U sc20 f zrun Ps →
      locDfs56 fuel (enc8 y) T sc20 f zrun=true
  | 0,_,_,_,_,_,_,_,_,_,_,_,_=>rfl
  | fuel+1,y,U,T,sc20,f,zrun,Ps,hy,hU,hT,hzf,hloc=>by
    change sel(Nat.beq f 0&&Nat.ble 56 sc20,true,_)=true
    rw [N8Line1Local.cond_rec]
    cases hdone:(Nat.beq f 0&&Nat.ble 56 sc20) with
    | true=>rfl
    | false =>
      dsimp only [Bool.cond_false]
      cases hloc with
      | done h56 =>
        have:(Nat.beq 0 0&&Nat.ble 56 sc20)=true:=by simp [Nat.ble_eq.mpr h56]
        rw [this] at hdone;cases hdone
      | @step0 _ _ _ _ _ ek P rest hek hP hnew hpw hs5 hf1 hz5 hnext =>
        have hpW:=permW_seam8W hy ek
        have hP_perm:∀ w∈P,PermW 8 w:=by
          intro w hw;rw [hP] at hw
          rcases List.mem_map.mp hw with ⟨i,hi,rfl⟩
          exact permW_pieceBlkW hpW (by have:=List.mem_range.mp hi;omega)
        have hU':∀ u∈U++P,PermW 8 u:=fun u hu=>by
          rcases List.mem_append.mp hu with h | h;exact hU u h;exact hP_perm u h
        have hwalk:∀ (a0:Bool),a0=true →
            locWalk (locDfs56 fuel) sc20 f zrun a0 7 (seam8 (enc8 y) ek) T=true:=by
          intro a0 ha0
          rw [seam8_enc8 hy ek]
          have hnew':∀ i<7 - 0,∀ u∈U,¬ u ~r pieceBlkW (seam8W y ek) (0+i):=fun i hi u hu=>by
            simpa using hnew _ (hP▸List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩) u hu
          have hpw':∀ i<7 - 0,∀ j<7 - 0,i<j →
              ¬ pieceBlkW (seam8W y ek) (0+i) ~r pieceBlkW (seam8W y ek) (0+j):=by
            intro i hi j hj hij
            have:=List.pairwise_iff_getElem.mp (hP▸hpw) i j
              (by simp [pieceWords];omega) (by simp [pieceWords];omega) hij
            simpa [pieceWords] using this
          refine locWalk_true (locDfs56 fuel) sc20 f zrun a0 7 (seam8W y ek) 0 T U 0 (by omega) (by omega)
            hpW hT hU hnew' hpw' (fun _=>⟨ha0,hf1,hz5⟩) (fun h=>by omega) ?_
          intro T' hT'
          have hT'':LInv T' (U++P):=by simpa [hP,pieceWords] using hT'
          refine ⟨fun _=>?_,fun h=>by omega⟩
          exact locDfs56_complete fuel ((permW_pieceBlkW hpW (by omega)).rotate 7) hU' hT'' (fun _=>rfl) hnext
        rw [N8Line1Local.cond_rec]
        cases hskip:(Nat.ble 1 zrun&&Nat.ble sc20 (sel(Nat.ble 2 zrun,28,26))) with
        | true =>
          dsimp only [Bool.cond_true]
          simp only [Bool.and_eq_true] at hskip
          have hek5:ek=5:=hs5 (Nat.le_of_ble_eq_true hskip.1)
          subst hek5
          exact hwalk true rfl
        | false =>
          dsimp only [Bool.cond_false]
          change (locWalk (locDfs56 fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 0) T ||
            locWalk (locDfs56 fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 1) T ||
            locWalk (locDfs56 fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 2) T ||
            locWalk (locDfs56 fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 3) T ||
            locWalk (locDfs56 fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 4) T ||
            locWalk (locDfs56 fuel) sc20 f zrun true 7 (seam8 (enc8 y) 5) T)=true
          have hcase:ek=0\/ek=1\/ek=2\/ek=3\/ek=4\/ek=5:=by omega
          rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl
          · have ha0:Nat.beq zrun 0=true:=by
              have:zrun=0:=by by_contra hne;have:=hs5 (by omega);omega
              rw [this];rfl
            rw [hwalk _ ha0];simp
          · have ha0:Nat.beq zrun 0=true:=by
              have:zrun=0:=by by_contra hne;have:=hs5 (by omega);omega
              rw [this];rfl
            rw [hwalk _ ha0];simp
          · have ha0:Nat.beq zrun 0=true:=by
              have:zrun=0:=by by_contra hne;have:=hs5 (by omega);omega
              rw [this];rfl
            rw [hwalk _ ha0];simp
          · have ha0:Nat.beq zrun 0=true:=by
              have:zrun=0:=by by_contra hne;have:=hs5 (by omega);omega
              rw [this];rfl
            rw [hwalk _ ha0];simp
          · have ha0:Nat.beq zrun 0=true:=by
              have:zrun=0:=by by_contra hne;have:=hs5 (by omega);omega
              rw [this];rfl
            rw [hwalk _ ha0];simp
          · rw [hwalk true rfl];simp
      | @stepPos _ _ _ _ _ ek d P rest hek hdpos hd hP hnew hpw hcost hf0 hnext =>
        have hpW:=permW_seam8W hy ek
        have hP_perm:∀ w∈P,PermW 8 w:=by
          intro w hw;rw [hP] at hw
          rcases List.mem_map.mp hw with ⟨i,hi,rfl⟩
          exact permW_pieceBlkW hpW (by have:=List.mem_range.mp hi;omega)
        have hU':∀ u∈U++P,PermW 8 u:=fun u hu=>by
          rcases List.mem_append.mp hu with h | h;exact hU u h;exact hP_perm u h
        have hwalk:∀ (a0:Bool),locWalk (locDfs56 fuel) sc20 f zrun a0 7 (seam8 (enc8 y) ek) T=true:=by
          intro a0
          rw [seam8_enc8 hy ek]
          have hnew':∀ i<7 - d,∀ u∈U,¬ u ~r pieceBlkW (seam8W y ek) (0+i):=fun i hi u hu=>by
            simpa using hnew _ (hP▸List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩) u hu
          have hpw':∀ i<7 - d,∀ j<7 - d,i<j →
              ¬ pieceBlkW (seam8W y ek) (0+i) ~r pieceBlkW (seam8W y ek) (0+j):=by
            intro i hi j hj hij
            have:=List.pairwise_iff_getElem.mp (hP▸hpw) i j
              (by simp [pieceWords];omega) (by simp [pieceWords];omega) hij
            simpa [pieceWords] using this
          refine locWalk_true (locDfs56 fuel) sc20 f zrun a0 7 (seam8W y ek) 0 T U d (by omega) (by omega)
            hpW hT hU hnew' hpw' (fun h=>by omega) (fun _=>⟨hcost,hf0⟩) ?_
          intro T' hT'
          have hT'':LInv T' (U++P):=by simpa [hP,pieceWords] using hT'
          refine ⟨fun h=>by omega,fun _=>?_⟩
          have h6:0+7 - 1 - d=6 - d:=by omega
          rw [h6]
          exact locDfs56_complete fuel ((permW_pieceBlkW hpW (by omega)).rotate 7) hU' hT'' (fun h=>by omega) hnext
        rw [N8Line1Local.cond_rec]
        cases hskip:(Nat.ble 1 zrun&&Nat.ble sc20 (sel(Nat.ble 2 zrun,28,26))) with
        | true =>
          simp only [Bool.and_eq_true] at hskip
          have hz1:1<=zrun:=Nat.le_of_ble_eq_true hskip.1
          have hscle:sc20<=if 2<=zrun then 28 else 26:=by
            have:=Nat.le_of_ble_eq_true hskip.2
            rw [N8Line1Local.cond_rec] at this
            by_cases h2:2<=zrun
            · rw [Nat.ble_eq.mpr h2] at this;simpa [h2] using this
            · rw [ble_eq_false_of_lt (by omega)] at this;simpa [h2] using this
          have hlt:=(hf0 (hzf hz1)).1
          omega
        | false =>
          dsimp only [Bool.cond_false]
          change (locWalk (locDfs56 fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 0) T ||
            locWalk (locDfs56 fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 1) T ||
            locWalk (locDfs56 fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 2) T ||
            locWalk (locDfs56 fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 3) T ||
            locWalk (locDfs56 fuel) sc20 f zrun (Nat.beq zrun 0) 7 (seam8 (enc8 y) 4) T ||
            locWalk (locDfs56 fuel) sc20 f zrun true 7 (seam8 (enc8 y) 5) T)=true
          have hcase:ek=0\/ek=1\/ek=2\/ek=3\/ek=4\/ek=5:=by omega
          rcases hcase with rfl | rfl | rfl | rfl | rfl | rfl<;>(rw [hwalk _];simp)
theorem checkKeyRange56_at:∀ cnt start k,
    checkKeyRange56 start cnt=true->start<=k->k<start+cnt->checkKey56 k=true
  | 0,_,_,_,h1,h2=>by omega
  | cnt+1,start,k,h,h1,h2=>by
    change (checkKey56 start&&checkKeyRange56 (start+1) cnt)=true at h
    simp only [Bool.and_eq_true] at h
    by_cases he:k=start
    · subst he;exact h.1
    · exact checkKeyRange56_at cnt (start+1) k h.2 (by omega) (by omega)
theorem checkKey56_ok {k:ℕ} (hk:k<150):checkKey56 k=true:=by
  by_cases h50:k<50
  · exact checkKeyRange56_at 50 0 k locTable56_ok_0 (by omega) (by omega)
  · by_cases h100:k<100
    · exact checkKeyRange56_at 50 50 k locTable56_ok_1 (by omega) (by omega)
    · exact checkKeyRange56_at 50 100 k locTable56_ok_2 (by omega) (by omega)
theorem locMinPack56_sound {pz pd z ek d sc20 f:ℕ} {y:List ℕ} {U:List (List ℕ)} {P:List (List ℕ)} {rest:List (List (List ℕ))}
    (hpz:pz<=4) (hpd1:1<=pd) (hpd6:pd<=6) (hz:z<=4) (hek:ek<6) (hd:d<=6)
    (hf:(z=0->f=1\/f=2)/\(1<=z->f=0))
    (hy:PermW 8 y) (hU:∀ u∈U,PermW 8 u)
    (hseed:SeedMatch pz pd z y U)
    (hloc:LocChain 56 y U sc20 f z (P::rest))
    (hP:P=pieceWords (seam8W y ek) (7 - d)) :
    Nat.land (Nat.shiftRight (locMinPack56 (pz*30+(pd - 1)*5+z)) (7*(7*ek+d))) 127<=sc20:=by
  by_contra hlt
  have hkey_lt:pz*30+(pd - 1)*5+z<150:=by omega
  have hck:=checkKey56_ok hkey_lt
  unfold checkKey56 at hck;dsimp only at hck
  have hdiv:Nat.div (pz*30+(pd - 1)*5+z) 30=pz:=
    show (pz*30+(pd - 1)*5+z) / 30=pz by omega
  have hmod:Nat.mod (pz*30+(pd - 1)*5+z) 30=(pd - 1)*5+z:=
    show (pz*30+(pd - 1)*5+z)%30=(pd - 1)*5+z by omega
  have hpd_eq:Nat.add (Nat.div ((pd - 1)*5+z) 5) 1=pd:=
    show ((pd - 1)*5+z) / 5+1=pd by omega
  have hz_eq:Nat.mod ((pd - 1)*5+z) 5=z:=
    show ((pd - 1)*5+z)%5=z by omega
  rw [hdiv,hmod,hpd_eq,hz_eq] at hck
  rcases hseed with ⟨u0,T,hu0,hss,hT⟩
  rw [hss] at hck;dsimp only at hck
  set thr:=Nat.land (Nat.shiftRight (locMinPack56 (pz*30+(pd - 1)*5+z)) (7*(7*ek+d))) 127
  have hthr_pos:0<thr:=by omega
  obtain ⟨sc_thr,hthr_eq⟩:∃ sc_thr,thr=sc_thr+1:=⟨thr - 1,by omega⟩
  have hsc_le:sc20<=sc_thr:=by omega
  have hdead:checkOneMoveDead56 (enc8 (y.map (relab u0))) T (sel(Nat.beq z 0,2,0)) z ek d (sc_thr+1)=true:=by
    rw [←hthr_eq]
    unfold checkAllMoves56 at hck
    simp only [Bool.and_eq_true] at hck
    have hEk :
        (let c:=fun d =>
          checkOneMoveDead56 (enc8 (y.map (relab u0))) T (sel(Nat.beq z 0,2,0)) z ek d
            (Nat.land (Nat.shiftRight (locMinPack56 (pz*30+(pd - 1)*5+z)) (Nat.mul 7 (Nat.add (Nat.mul 7 ek) d))) 127)
        c 0&&c 1&&c 2&&c 3&&c 4&&c 5&&c 6)=true:=by
      have:ek=0\/ek=1\/ek=2\/ek=3\/ek=4\/ek=5:=by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · simpa only [Bool.and_eq_true] using hck.1.1.1.1.1
      · simpa only [Bool.and_eq_true] using hck.1.1.1.1.2
      · simpa only [Bool.and_eq_true] using hck.1.1.1.2
      · simpa only [Bool.and_eq_true] using hck.1.1.2
      · simpa only [Bool.and_eq_true] using hck.1.2
      · simpa only [Bool.and_eq_true] using hck.2
    simp only [Bool.and_eq_true] at hEk
    have:d=0\/d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hEk.1.1.1.1.1.1
    · exact hEk.1.1.1.1.1.2
    · exact hEk.1.1.1.1.2
    · exact hEk.1.1.1.2
    · exact hEk.1.1.2
    · exact hEk.1.2
    · exact hEk.2
  set f_tbl:=sel(Nat.beq z 0,2,0)
  have hf_rel:f=f_tbl\/(f=1/\f_tbl=2):=by
    by_cases hz0:z=0
    · have hft:f_tbl=2:=by dsimp only [f_tbl];rw [hz0];rfl
      rw [hft];rcases hf.1 hz0 with rfl | rfl;exact Or.inr ⟨rfl,rfl⟩;exact Or.inl rfl
    · have hft:f_tbl=0:=by dsimp only [f_tbl];rw [N8Line1Local.cond_rec,beq_false_ne hz0];rfl
      rw [hft,hf.2 (by omega)];exact Or.inl rfl
  have hloc':=locChain_relabel hu0 hy hU (locChain_mono hsc_le hf_rel hloc)
  have hP'_eq:P.map (List.map (relab u0))=pieceWords (seam8W (y.map (relab u0)) ek) (7 - d):=by
    rw [hP];unfold pieceWords;rw [List.map_map]
    apply List.map_congr_left;intro i hi;dsimp only [Function.comp_def]
    rw [map_pieceBlkW _ _ (permW_seam8W hy ek).2.1 i (by have:=List.mem_range.mp hi;omega),map_seam8W _ _ hy.2.1 ek]
  have hyr:=hu0.map_relab hy
  have hUr:∀ u∈U.map (List.map (relab u0)),PermW 8 u:=fun u hu=>by
    rcases List.mem_map.mp hu with ⟨u1,hu1,rfl⟩;exact hu0.map_relab (hU u1 hu1)
  have hek_inj:∀ ek'<6,seam8W (y.map (relab u0)) ek'=seam8W (y.map (relab u0)) ek->ek'=ek:=
    fun ek' hek' hhd_eq=>seam8W_inj hyr hek' hek hhd_eq
  generalize hft_def:f_tbl=ft at hdead hloc'
  cases hloc' with
  | @step0 _ _ _ _ _ ek' _ rest' hek' hP' hnew' hpw' hs5 hf1 hz5 hnext =>
    have hd_eq:d=0:=by
      have hlen:=congrArg List.length (hP'.symm.trans hP'_eq)
      simp [pieceWords] at hlen;omega
    subst hd_eq
    have hek_eq:ek'=ek:=hek_inj ek' hek' (by
      have h1:=congrArg (fun l=>l.headD []) (hP'.symm.trans hP'_eq)
      simpa [pieceWords,range_succ_cons,pieceBlkW] using h1)
    subst ek'
    rcases pushPiece_complete (k:=7) (by omega) (by omega) (permW_seam8W hyr ek) hT hUr
      (fun w hw u hu=>hnew' w (hP'▸hw) u hu) (hP'▸hpw') with ⟨T',hpp_eq,hT'⟩
    have hT'':LInv T' (U.map (List.map (relab u0))++P.map (List.map (relab u0))):=hP'▸hT'
    have hU'':∀ u∈U.map (List.map (relab u0))++P.map (List.map (relab u0)),PermW 8 u:=fun u hu=>by
      rcases List.mem_append.mp hu with h | h
      · exact hUr u h
      · rw [hP'] at h;rcases List.mem_map.mp h with ⟨i,hi,rfl⟩
        exact permW_pieceBlkW (permW_seam8W hyr ek) (by have:=List.mem_range.mp hi;omega)
    unfold checkOneMoveDead56 at hdead
    rw [seam8_enc8 hyr ek] at hdead
    change (match pushPiece 7 (enc8 (seam8W (y.map (relab u0)) ek)) T with | none=>true | some p=>_)=true at hdead
    rw [hpp_eq] at hdead;dsimp only at hdead
    rw [N8Line1Local.cond_rec] at hdead
    simp only [Nat.beq_refl,Bool.cond_true] at hdead
    have hbad1:(Nat.ble 1 z&&!(Nat.beq ek 5))=false:=by
      cases h1z:Nat.ble 1 z with
      | false=>rfl
      | true=>rw [hs5 (Nat.le_of_ble_eq_true h1z)];rfl
    rw [N8Line1Local.cond_rec,hbad1] at hdead;dsimp only [Bool.cond_false] at hdead
    rw [N8Line1Local.cond_rec,beq_false_ne hf1] at hdead;dsimp only [Bool.cond_false] at hdead
    rw [N8Line1Local.cond_rec,ble_eq_false_of_lt hz5] at hdead;dsimp only [Bool.cond_false] at hdead
    have hdfs:=locDfs56_complete 14 ((permW_pieceBlkW (permW_seam8W hyr ek) (by omega)).rotate 7) hU'' hT'' (fun _=>rfl) hnext
    rw [hdfs] at hdead;cases hdead
  | @stepPos _ _ _ _ _ ek' d' _ rest' hek' hd'pos hd' hP' hnew' hpw' hcost hf0 hnext =>
    have hd_eq:d'=d:=by
      have hlen:=congrArg List.length (hP'.symm.trans hP'_eq)
      simp [pieceWords] at hlen;omega
    subst d'
    have hek_eq:ek'=ek:=hek_inj ek' hek' (by
      have h1:=congrArg (fun l=>l.headD []) (hP'.symm.trans hP'_eq)
      cases hm:7 - d with
      | zero=>omega
      | succ m=>rw [hm] at h1;simpa [pieceWords,range_succ_cons,pieceBlkW] using h1)
    subst ek'
    rcases pushPiece_complete (k:=7 - d) (by omega) (by omega) (permW_seam8W hyr ek) hT hUr
      (fun w hw u hu=>hnew' w (hP'▸hw) u hu) (hP'▸hpw') with ⟨T',hpp_eq,hT'⟩
    have hT'':LInv T' (U.map (List.map (relab u0))++P.map (List.map (relab u0))):=hP'▸hT'
    have hU'':∀ u∈U.map (List.map (relab u0))++P.map (List.map (relab u0)),PermW 8 u:=fun u hu=>by
      rcases List.mem_append.mp hu with h | h
      · exact hUr u h
      · rw [hP'] at h;rcases List.mem_map.mp h with ⟨i,hi,rfl⟩
        exact permW_pieceBlkW (permW_seam8W hyr ek) (by have:=List.mem_range.mp hi;omega)
    unfold checkOneMoveDead56 at hdead
    rw [seam8_enc8 hyr ek] at hdead
    simp only [Nat.sub_eq] at hdead
    rw [hpp_eq] at hdead;dsimp only at hdead
    rw [N8Line1Local.cond_rec,beq_false_ne (by omega:d≠0)] at hdead;dsimp only [Bool.cond_false] at hdead
    rw [N8Line1Local.cond_rec,ble_eq_false_of_lt (by simpa [Nat.add_eq,Nat.mul_eq] using hcost)] at hdead
    dsimp only [Bool.cond_false] at hdead
    rw [show 7 - d - 1=6 - d by omega] at hdead
    have hdfs:=locDfs56_complete 14 ((permW_pieceBlkW (permW_seam8W hyr ek) (by omega)).rotate 7) hU'' hT'' (fun h=>by omega) hnext
    rw [N8Line1Local.cond_rec] at hdead
    by_cases hft0:ft=0
    · rw [hft0] at hdead hnext hdfs
      simp only [Nat.beq_refl,Bool.cond_true] at hdead
      rcases hf0 hft0 with ⟨hza,hd1⟩
      have hz_eq:(sel(Nat.ble 2 z,28,26))=if 2<=z then 28 else 26:=by
        rw [N8Line1Local.cond_rec]
        by_cases h2:2<=z
        · rw [Nat.ble_eq.mpr h2];simp [h2]
        · rw [ble_eq_false_of_lt (by omega)];simp [h2]
      rw [N8Line1Local.cond_rec,hz_eq,ble_eq_false_of_lt hza] at hdead;dsimp only [Bool.cond_false] at hdead
      rw [N8Line1Local.cond_rec] at hdead
      by_cases hdeq1:d=1
      · subst hdeq1
        simp only [Nat.beq_refl,Bool.cond_true] at hdead
        have h26:=hd1 rfl
        rw [N8Line1Local.cond_rec,ble_eq_false_of_lt (by simpa [Nat.add_eq,Nat.sub_eq,Nat.mul_eq] using h26)] at hdead
        dsimp only [Bool.cond_false] at hdead
        simp only [show ¬ (2:ℕ)<=1 by omega,↓reduceIte] at hdfs
        change !locDfs56 14 _ T' (sc_thr+4 - 9*1) 1 0=true at hdead
        rw [hdfs] at hdead;cases hdead
      · rw [beq_false_ne hdeq1] at hdead;dsimp only [Bool.cond_false] at hdead
        simp only [show 2<=d by omega,↓reduceIte] at hdfs
        change !locDfs56 14 _ T' (sc_thr+4 - 9*d) 2 0=true at hdead
        rw [hdfs] at hdead;cases hdead
    · rw [beq_false_ne hft0] at hdead;dsimp only [Bool.cond_false] at hdead
      have hsel:(sel(Nat.ble 2 d,2,ft))=if 2<=d then 2 else ft:=by
        rw [N8Line1Local.cond_rec]
        by_cases h2:2<=d
        · rw [Nat.ble_eq.mpr h2];simp [h2]
        · rw [ble_eq_false_of_lt (by omega)];simp [h2]
      rw [hsel] at hdead
      simp only [hft0,↓reduceIte] at hdfs
      change !locDfs56 14 _ T' (sc_thr+4 - 9*d) (if 2<=d then 2 else ft) 0=true at hdead
      rw [hdfs] at hdead;cases hdead
noncomputable def checkLocMinLe56 : Bool :=
  (List.range 150).all fun k =>
    let a := locMinPack k; let b := locMinPack56 k
    (List.range 42).all fun m =>
      let ta := Nat.land (Nat.shiftRight a (7 * m)) 127
      let tb := Nat.land (Nat.shiftRight b (7 * m)) 127
      Nat.ble ta tb || Nat.ble 52 tb
theorem locMinPack_le_56_ok : checkLocMinLe56 = true := by decide +kernel
theorem locMinPack_of_loc56 {pz pd z ek d sc20 f:ℕ} {y:List ℕ} {U:List (List ℕ)} {P:List (List ℕ)} {rest:List (List (List ℕ))}
    (hpz:pz<=4) (hpd1:1<=pd) (hpd6:pd<=6) (hz:z<=4) (hek:ek<6) (hd:d<=6)
    (hf:(z=0->f=1\/f=2)/\(1<=z->f=0))
    (hy:PermW 8 y) (hU:∀ u∈U,PermW 8 u)
    (hseed:SeedMatch pz pd z y U)
    (hloc:LocChain 56 y U sc20 f z (P::rest))
    (hP:P=pieceWords (seam8W y ek) (7 - d))
    (h52:sc20<52) :
    Nat.land (Nat.shiftRight (locMinPack (pz*30+(pd - 1)*5+z)) (7*(7*ek+d))) 127<=sc20:=by
  have h56:=locMinPack56_sound hpz hpd1 hpd6 hz hek hd hf hy hU hseed hloc hP
  have hk:pz*30+(pd - 1)*5+z<150:=by omega
  have hm:7*ek+d<42:=by omega
  have h1:=List.all_eq_true.mp (List.all_eq_true.mp locMinPack_le_56_ok _ (List.mem_range.mpr hk)) _ (List.mem_range.mpr hm)
  simp only [Bool.or_eq_true] at h1
  rcases h1 with hle | hge
  · exact le_trans (Nat.le_of_ble_eq_true hle) h56
  · have:=Nat.le_of_ble_eq_true hge;omega
theorem nat_rec_range {P:ℕ->Bool}:∀ cnt start k,
    @Nat.rec (fun _=>ℕ->Bool) (fun _=>true) (fun _ ih i=>P i&&ih (Nat.add i 1)) cnt start=true →
    start<=k->k<start+cnt->P k=true
  | 0,_,_,_,h1,h2=>by omega
  | cnt+1,start,k,h,h1,h2=>by
    dsimp only at h;simp only [Bool.and_eq_true] at h
    by_cases he:k=start
    · subst he;exact h.1
    · exact nat_rec_range cnt (start+1) k h.2 (by omega) (by omega)
theorem fastPack_entry_ok {idx:ℕ} (hidx:idx<30):checkFastEntry idx=true:=
  nat_rec_range 30 0 idx fastPack_ok (by omega) (by omega)
theorem fastMax_entry_ok {idx:ℕ} (hidx:idx<30):checkFastMaxEntry idx=true:=
  nat_rec_range 30 0 idx fastMaxTbl_ok (by omega) (by omega)
theorem fastZ1Max_entry_ok {idx:ℕ} (hidx:idx<30):checkFastZ1MaxEntry idx=true:=
  nat_rec_range 30 0 idx fastZ1MaxTbl_ok (by omega) (by omega)
theorem fsLut8_eq {idx sc:ℕ} (hidx:idx<30) (hsc:sc<52) :
    Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft idx 6) sc) 3)) 255 =
      expectedFsFwd8 idx sc:=by
  have h1:=nat_rec_range (P:=fun i =>
    @Nat.rec (fun _=>ℕ->Bool) (fun _=>true)
      (fun _ ihS s =>
        Nat.beq (Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft i 6) s) 3)) 255) (expectedFsFwd8 i s) &&
        ihS (Nat.add s 1)) 52 0) 30 0 idx fsLut8_ok (by omega) (by omega)
  have h2:=nat_rec_range (P:=fun s =>
    Nat.beq (Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft idx 6) s) 3)) 255) (expectedFsFwd8 idx s))
    52 0 sc h1 (by omega) (by omega)
  exact Nat.eq_of_beq_eq_true h2
theorem fsBwLut8_eq {idx sc16:ℕ} (hidx:idx<30) (hsc:sc16<55) :
    Nat.land (Nat.shiftRight fsBwLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft idx 6) sc16) 3)) 255 =
      expectedFsBw8 idx sc16:=by
  have h1:=nat_rec_range (P:=fun i =>
    @Nat.rec (fun _=>ℕ->Bool) (fun _=>true)
      (fun _ ihS s =>
        Nat.beq (Nat.land (Nat.shiftRight fsBwLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft i 6) s) 3)) 255) (expectedFsBw8 i s) &&
        ihS (Nat.add s 1)) 55 0) 30 0 idx fsBwLut8_ok (by omega) (by omega)
  have h2:=nat_rec_range (P:=fun s =>
    Nat.beq (Nat.land (Nat.shiftRight fsBwLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft idx 6) s) 3)) 255) (expectedFsBw8 idx s))
    55 0 sc16 h1 (by omega) (by omega)
  exact Nat.eq_of_beq_eq_true h2
theorem smProbe_eq {idx fc sc20:ℕ} (hidx:idx<30) (hfc:fc<7) (h8:8<=sc20) (h66:sc20<=66) :
    smProbe (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 7 idx) fc) 6) (Nat.sub sc20 8)) =
      expectedSmFwd idx fc sc20:=by
  have hrange:∀ s,s ≤ idx->idx<s+5->checkSmRange s 5=true →
      smProbe (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 7 idx) fc) 6) (Nat.sub sc20 8)) =
        expectedSmFwd idx fc sc20:=by
    intro s hs1 hs2 hchk
    unfold checkSmRange at hchk
    have h1:=nat_rec_range (P:=fun i =>
      @Nat.rec (fun _=>ℕ->Bool) (fun _=>true)
        (fun _ ihF fc' =>
          @Nat.rec (fun _=>ℕ->Bool) (fun _=>true)
            (fun _ ihS k=>Nat.beq (smProbe (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 7 i) fc') 6) k)) (expectedSmFwd i fc' (Nat.add k 8))&&ihS (Nat.add k 1))
            59 0&&ihF (Nat.add fc' 1))
        7 0) 5 s idx hchk hs1 hs2
    have h2:=nat_rec_range (P:=fun fc' =>
      @Nat.rec (fun _=>ℕ->Bool) (fun _=>true)
        (fun _ ihS k=>Nat.beq (smProbe (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 7 idx) fc') 6) k)) (expectedSmFwd idx fc' (Nat.add k 8))&&ihS (Nat.add k 1))
        59 0) 7 0 fc h1 (by omega) (by omega)
    have h3:=nat_rec_range (P:=fun k =>
      Nat.beq (smProbe (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 7 idx) fc) 6) k)) (expectedSmFwd idx fc (Nat.add k 8)))
      59 0 (sc20 - 8) h2 (by omega) (by omega)
    have heq:=Nat.eq_of_beq_eq_true h3
    simpa [Nat.add_eq,Nat.sub_eq,show sc20 - 8+8=sc20 by omega] using heq
  by_cases h5:idx<5
  · exact hrange 0 (by omega) (by omega) smLut_ok_0
  · by_cases h10:idx<10
    · exact hrange 5 (by omega) (by omega) smLut_ok_1
    · by_cases h15:idx<15
      · exact hrange 10 (by omega) (by omega) smLut_ok_2
      · by_cases h20:idx<20
        · exact hrange 15 (by omega) (by omega) smLut_ok_3
        · by_cases h25:idx<25
          · exact hrange 20 (by omega) (by omega) smLut_ok_4
          · exact hrange 25 (by omega) (by omega) smLut_ok_5
theorem bwSmProbe_eq {idx fc sc20:ℕ} (hidx:idx<30) (hfc:fc<6) (h11:11<=sc20) (h64:sc20<=64) :
    bwSmProbe (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 6 idx) fc) 6) (Nat.sub sc20 11)) =
      expectedSmBw idx fc sc20:=by
  have hrange:∀ s,s ≤ idx->idx<s+5->checkBwSmRange s 5=true →
      bwSmProbe (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 6 idx) fc) 6) (Nat.sub sc20 11)) =
        expectedSmBw idx fc sc20:=by
    intro s hs1 hs2 hchk
    unfold checkBwSmRange at hchk
    have h1:=nat_rec_range (P:=fun i =>
      @Nat.rec (fun _=>ℕ->Bool) (fun _=>true)
        (fun _ ihF fc' =>
          @Nat.rec (fun _=>ℕ->Bool) (fun _=>true)
            (fun _ ihS k=>Nat.beq (bwSmProbe (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 6 i) fc') 6) k)) (expectedSmBw i fc' (Nat.add k 11))&&ihS (Nat.add k 1))
            54 0&&ihF (Nat.add fc' 1))
        6 0) 5 s idx hchk hs1 hs2
    have h2:=nat_rec_range (P:=fun fc' =>
      @Nat.rec (fun _=>ℕ->Bool) (fun _=>true)
        (fun _ ihS k=>Nat.beq (bwSmProbe (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 6 idx) fc') 6) k)) (expectedSmBw idx fc' (Nat.add k 11))&&ihS (Nat.add k 1))
        54 0) 6 0 fc h1 (by omega) (by omega)
    have h3:=nat_rec_range (P:=fun k =>
      Nat.beq (bwSmProbe (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 6 idx) fc) 6) k)) (expectedSmBw idx fc (Nat.add k 11)))
      54 0 (sc20 - 11) h2 (by omega) (by omega)
    have heq:=Nat.eq_of_beq_eq_true h3
    simpa [Nat.add_eq,Nat.sub_eq,show sc20 - 11+11=sc20 by omega] using heq
  by_cases h5:idx<5
  · exact hrange 0 (by omega) (by omega) bwSmLut_ok_0
  · by_cases h10:idx<10
    · exact hrange 5 (by omega) (by omega) bwSmLut_ok_1
    · by_cases h15:idx<15
      · exact hrange 10 (by omega) (by omega) bwSmLut_ok_2
      · by_cases h20:idx<20
        · exact hrange 15 (by omega) (by omega) bwSmLut_ok_3
        · by_cases h25:idx<25
          · exact hrange 20 (by omega) (by omega) bwSmLut_ok_4
          · exact hrange 25 (by omega) (by omega) bwSmLut_ok_5
def checkTblBounds:Bool:=
  (List.range 30).all (fun idx=>Nat.ble (fastMax idx) 27&&Nat.ble (fastZ1Max idx) 32)
theorem tblBounds_ok:checkTblBounds=true:=by decide +kernel
theorem fastMax_le_27 {idx:ℕ} (h:idx<30):fastMax idx<=27:=by
  have:=List.all_eq_true.mp tblBounds_ok idx (List.mem_range.mpr h)
  simp only [Bool.and_eq_true] at this;exact Nat.le_of_ble_eq_true this.1
theorem fastZ1Max_le_32 {idx:ℕ} (h:idx<30):fastZ1Max idx<=32:=by
  have:=List.all_eq_true.mp tblBounds_ok idx (List.mem_range.mpr h)
  simp only [Bool.and_eq_true] at this;exact Nat.le_of_ble_eq_true this.2
def checkFsLut8Mono:Bool:=
  (List.range 30).all (fun idx =>
    (List.range 51).all (fun sc =>
      let m1:=Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft idx 6) sc) 3)) 255
      let m2:=Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft idx 6) (sc+1)) 3)) 255
      Nat.beq (Nat.land m1 m2) m1))
theorem fsLut8_mono_step_ok:checkFsLut8Mono=true:=by decide +kernel
theorem fsLut8_bit_mono {idx sc1 sc2 b:ℕ} (hidx:idx<30) (hle:sc1<=sc2) (h52:sc2<52)
    (hb:Nat.land (Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft idx 6) sc1) 3)) 255) b≠0) :
    Nat.land (Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft idx 6) sc2) 3)) 255) b≠0:=by
  induction hle with
  | refl=>exact hb
  | @step sc' hle' ih =>
    have hprev:=ih (by omega)
    have h1:=List.all_eq_true.mp fsLut8_mono_step_ok idx (List.mem_range.mpr hidx)
    have h2:=Nat.eq_of_beq_eq_true (List.all_eq_true.mp h1 sc' (List.mem_range.mpr (by omega)))
    intro h0
    apply hprev
    apply Nat.eq_of_testBit_eq;intro i
    rw [Nat.zero_testBit]
    set v1:=Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft idx 6) sc') 3)) 255
    set v2:=Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft idx 6) (sc'+1)) 3)) 255
    have htb0:(v2 &&& b).testBit i=false:=by
      change (Nat.land v2 b).testBit i=false;rw [h0,Nat.zero_testBit]
    have htb2:(v1 &&& v2).testBit i=v1.testBit i:=congrArg (fun n=>n.testBit i) h2
    change (v1 &&& b).testBit i=false
    rw [Nat.testBit_and] at htb0 htb2 ⊢
    cases hm1:v1.testBit i<;>cases hm2:v2.testBit i<;>cases hbi:b.testBit i<;>simp_all
theorem lor_testBit_left {a b i:ℕ} (h:a.testBit i=true):(Nat.lor a b).testBit i=true:=by
  change (a ||| b).testBit i=true;rw [Nat.testBit_or,h];rfl
theorem lor_testBit_right {a b i:ℕ} (h:b.testBit i=true):(Nat.lor a b).testBit i=true:=by
  change (a ||| b).testBit i=true;rw [Nat.testBit_or,h];simp
theorem shiftLeft_lor_testBit {m3 m2 b i:ℕ}
    (h:(Nat.lor (Nat.shiftLeft m3 4) m2).testBit i=true)
    (hm3:∀ j,m3.testBit j=true->(Nat.lor m3 b).testBit j=true) :
    (Nat.lor (Nat.shiftLeft (Nat.lor m3 b) 4) m2).testBit i=true:=by
  change (((m3 ||| b) <<< 4) ||| m2).testBit i=true
  change ((m3 <<< 4) ||| m2).testBit i=true at h
  rw [Nat.testBit_or,Nat.testBit_shiftLeft] at h ⊢
  rw [Bool.or_eq_true] at h ⊢
  rcases h with h1 | h2
  · left
    simp only [decide_eq_true_eq,Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1,hm3 _ h1.2⟩
  · exact Or.inr h2
theorem sel_lor_mono {c:Bool} {a b j:ℕ} (h:a.testBit j=true) :
    (sel(c,Nat.lor a b,a)).testBit j=true:=by
  rw [N8Line1Local.cond_rec];cases c
  · exact h
  · exact lor_testBit_left h
theorem expectedFsFwd8Loop_pres {fp sc20 i:ℕ} :
    ∀ k z0 m2 m3,(Nat.lor (Nat.shiftLeft m3 4) m2).testBit i=true →
      (expectedFsFwd8Loop fp sc20 k z0 m2 m3).testBit i=true
  | 0,_,_,_,h=>h
  | k+1,z0,m2,m3,h=>by
    unfold expectedFsFwd8Loop;dsimp only
    have hstep:∀ (c2 c3:Bool) (b:ℕ),
        (Nat.lor (Nat.shiftLeft (sel(c3,Nat.lor m3 b,m3)) 4) (sel(c2,Nat.lor m2 b,m2))).testBit i=true:=by
      intro c2 c3 b
      change (((sel(c3,Nat.lor m3 b,m3) <<< 4) ||| sel(c2,Nat.lor m2 b,m2))).testBit i=true
      change ((m3 <<< 4) ||| m2).testBit i=true at h
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · left;simp only [decide_eq_true_eq,Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1,sel_lor_mono h1.2⟩
      · exact Or.inr (sel_lor_mono h2)
    rw [N8Line1Local.cond_rec]
    cases Nat.ble (Nat.land (Nat.shiftRight fp (Nat.add 7 (Nat.mul 21 z0))) 127) (Nat.add sc20 (Nat.shiftLeft z0 2))
    · exact hstep _ _ _
    · exact expectedFsFwd8Loop_pres k (Nat.add z0 1) _ _ (hstep _ _ _)
theorem expectedFsFwd8_bit_set {idx sc20 z d:ℕ}
    (hz1:1<=z) (hz4:z<=4) (hd:d=2\/d=3)
    (ht0:∀ j<z,Nat.land (Nat.shiftRight (fastPack idx) (7+21*j)) 127 ≤ sc20+4*j)
    (hokP:(if 2<=z then 29 else 27)<=sc20+4*z)
    (hcost:(if d=2 then 27 else 36)<=sc20+4*z)
    (htd:Nat.land (Nat.shiftRight (fastPack idx) (7+21*z+(if d=2 then 7 else 14))) 127<=sc20+4*z) :
    Nat.land (expectedFsFwd8 idx sc20) (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))≠0:=by
  have hloop:∀ (k z0 m2 m3:ℕ),z0 ≤ z->z<z0+k →
      (expectedFsFwd8Loop (fastPack idx) sc20 k z0 m2 m3).testBit (if d=2 then z - 1 else z+3)=true:=by
    intro k;induction k with
    | zero=>intro _ _ _ h1;omega
    | succ k ih =>
      intro z0 m2 m3 hle hlt
      unfold expectedFsFwd8Loop;dsimp only
      have hsh4:Nat.shiftLeft z0 2=4*z0:=by rw [shiftLeft_eq_mul0];omega
      by_cases heq:z0=z
      · subst z0
        have hokP_b:(Nat.ble 1 z&&Nat.ble (sel(Nat.ble 2 z,29,27)) (Nat.add sc20 (Nat.shiftLeft z 2)))=true:=by
          rw [Bool.and_eq_true,Nat.ble_eq.mpr hz1,N8Line1Local.cond_rec,hsh4]
          refine ⟨rfl,?_⟩
          by_cases h2:2<=z
          · rw [Nat.ble_eq.mpr h2];dsimp only [Bool.cond_true];exact Nat.ble_eq.mpr (by simpa [h2,Nat.add_eq] using hokP)
          · rw [ble_eq_false_of_lt (show z<2 by omega)];dsimp only [Bool.cond_false];exact Nat.ble_eq.mpr (by simpa [h2,Nat.add_eq] using hokP)
        set c2:=(Nat.ble 1 z&&Nat.ble (sel(Nat.ble 2 z,29,27)) (Nat.add sc20 (Nat.shiftLeft z 2)) &&
            Nat.ble 27 (Nat.add sc20 (Nat.shiftLeft z 2)) &&
            Nat.ble (Nat.land (Nat.shiftRight (fastPack idx) (Nat.add (Nat.add 7 (Nat.mul 21 z)) 7)) 127)
              (Nat.add sc20 (Nat.shiftLeft z 2)))
        set c3:=(Nat.ble 1 z&&Nat.ble (sel(Nat.ble 2 z,29,27)) (Nat.add sc20 (Nat.shiftLeft z 2)) &&
            Nat.ble 36 (Nat.add sc20 (Nat.shiftLeft z 2)) &&
            Nat.ble (Nat.land (Nat.shiftRight (fastPack idx) (Nat.add (Nat.add 7 (Nat.mul 21 z)) 14)) 127)
              (Nat.add sc20 (Nat.shiftLeft z 2)))
        have hset:(Nat.lor (Nat.shiftLeft (sel(c3,Nat.lor m3 (Nat.shiftLeft 1 (Nat.sub z 1)),m3)) 4)
            (sel(c2,Nat.lor m2 (Nat.shiftLeft 1 (Nat.sub z 1)),m2))).testBit (if d=2 then z - 1 else z+3)=true:=by
          rcases hd with rfl | rfl
          · simp only [↓reduceIte]
            have hw2:c2=true:=by
              dsimp only [c2];rw [Bool.and_eq_true,Bool.and_eq_true,hokP_b,hsh4]
              refine ⟨⟨rfl,Nat.ble_eq.mpr (by simpa [Nat.add_eq] using hcost)⟩,
                Nat.ble_eq.mpr (by simpa [Nat.add_eq,Nat.mul_eq] using htd)⟩
            apply lor_testBit_right
            rw [N8Line1Local.cond_rec,hw2];dsimp only [Bool.cond_true]
            apply lor_testBit_right
            change (1 <<< (z - 1)).testBit (z - 1)=true
            rw [Nat.testBit_shiftLeft];simp
          · simp only [show (3:ℕ)≠2 by omega,↓reduceIte]
            have hw3:c3=true:=by
              dsimp only [c3];rw [Bool.and_eq_true,Bool.and_eq_true,hokP_b,hsh4]
              refine ⟨⟨rfl,Nat.ble_eq.mpr (by simpa [Nat.add_eq] using hcost)⟩,
                Nat.ble_eq.mpr (by simpa [Nat.add_eq,Nat.mul_eq] using htd)⟩
            apply lor_testBit_left
            rw [N8Line1Local.cond_rec,hw3];dsimp only [Bool.cond_true]
            change ((m3 ||| (1 <<< (z - 1))) <<< 4).testBit (z+3)=true
            rw [Nat.testBit_shiftLeft,decide_eq_true (show (4:ℕ)<=z+3 by omega),Bool.true_and,
                Nat.testBit_or,Nat.testBit_shiftLeft,show z+3 - 4=z - 1 by omega]
            simp
        rw [N8Line1Local.cond_rec]
        cases Nat.ble (Nat.land (Nat.shiftRight (fastPack idx) (Nat.add 7 (Nat.mul 21 z))) 127) (Nat.add sc20 (Nat.shiftLeft z 2))
        · exact hset
        · exact expectedFsFwd8Loop_pres k (Nat.add z 1) _ _ hset
      · have hw0:Nat.ble (Nat.land (Nat.shiftRight (fastPack idx) (Nat.add 7 (Nat.mul 21 z0))) 127)
            (Nat.add sc20 (Nat.shiftLeft z0 2))=true:=by
          rw [hsh4];exact Nat.ble_eq.mpr (by simpa [Nat.add_eq,Nat.mul_eq] using ht0 z0 (by omega))
        rw [N8Line1Local.cond_rec,hw0];dsimp only [Bool.cond_true]
        exact ih (Nat.add z0 1) _ _ (by simp only [Nat.add_eq];omega) (by simp only [Nat.add_eq];omega)
  rw [bit_test_ne_zero]
  exact hloop 5 0 0 0 (by omega) (by omega)
theorem expectedFsBw8Loop_pres {fp sc20 i:ℕ} :
    ∀ k z0 m2 m3,(Nat.lor (Nat.shiftLeft m3 4) m2).testBit i=true →
      (expectedFsBw8Loop fp sc20 k z0 m2 m3).testBit i=true
  | 0,_,_,_,h=>h
  | k+1,z0,m2,m3,h=>by
    unfold expectedFsBw8Loop;dsimp only
    have hstep:∀ (c2 c3:Bool) (b:ℕ),
        (Nat.lor (Nat.shiftLeft (sel(c3,Nat.lor m3 b,m3)) 4) (sel(c2,Nat.lor m2 b,m2))).testBit i=true:=by
      intro c2 c3 b
      change (((sel(c3,Nat.lor m3 b,m3) <<< 4) ||| sel(c2,Nat.lor m2 b,m2))).testBit i=true
      change ((m3 <<< 4) ||| m2).testBit i=true at h
      rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · left;simp only [decide_eq_true_eq,Bool.and_eq_true] at h1 ⊢
        exact ⟨h1.1,sel_lor_mono h1.2⟩
      · exact Or.inr (sel_lor_mono h2)
    rw [N8Line1Local.cond_rec]
    cases Nat.ble (Nat.land (Nat.shiftRight fp (Nat.add 7 (Nat.mul 21 z0))) 127)
        (Nat.sub (Nat.add sc20 (Nat.shiftLeft z0 2)) 3)
    · exact hstep _ _ _
    · exact expectedFsBw8Loop_pres k (Nat.add z0 1) _ _ (hstep _ _ _)
theorem expectedFsBw8_bit_set {idx sc16 z d:ℕ}
    (hz1:1<=z) (hz4:z<=4) (hd:d=2\/d=3)
    (ht0:∀ j<z,Nat.land (Nat.shiftRight (fastPack idx) (7+21*j)) 127 ≤ (sc16+16)+4*j - 3)
    (hokP:(if z=4 then 34 else 32)<=(sc16+16)+4*z)
    (hcost:(if d=2 then 32 else 41)<=(sc16+16)+4*z)
    (htd:Nat.land (Nat.shiftRight (fastPack idx) (7+21*z+(if d=2 then 7 else 14))) 127<=(sc16+16)+4*z - 3) :
    Nat.land (expectedFsBw8 idx sc16) (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))≠0:=by
  have hloop:∀ (k z0 m2 m3:ℕ),z0 ≤ z->z<z0+k →
      (expectedFsBw8Loop (fastPack idx) (Nat.add sc16 16) k z0 m2 m3).testBit (if d=2 then z - 1 else z+3)=true:=by
    intro k;induction k with
    | zero=>intro _ _ _ h1;omega
    | succ k ih =>
      intro z0 m2 m3 hle hlt
      unfold expectedFsBw8Loop;dsimp only
      have hsh4:Nat.shiftLeft z0 2=4*z0:=by rw [shiftLeft_eq_mul0];omega
      by_cases heq:z0=z
      · subst z0
        have hokP_b:(Nat.ble 1 z&&Nat.ble (sel(Nat.beq z 4,34,32)) (Nat.add (Nat.add sc16 16) (Nat.shiftLeft z 2)))=true:=by
          rw [Bool.and_eq_true,Nat.ble_eq.mpr hz1,N8Line1Local.cond_rec,hsh4]
          refine ⟨rfl,?_⟩
          by_cases h4:z=4
          · rw [h4];exact Nat.ble_eq.mpr (by simpa [h4,Nat.add_eq] using hokP)
          · rw [beq_false_ne h4];exact Nat.ble_eq.mpr (by simpa [h4,Nat.add_eq] using hokP)
        set c2:=(Nat.ble 1 z&&Nat.ble (sel(Nat.beq z 4,34,32)) (Nat.add (Nat.add sc16 16) (Nat.shiftLeft z 2)) &&
            Nat.ble 32 (Nat.add (Nat.add sc16 16) (Nat.shiftLeft z 2)) &&
            Nat.ble (Nat.land (Nat.shiftRight (fastPack idx) (Nat.add (Nat.add 7 (Nat.mul 21 z)) 7)) 127)
              (Nat.sub (Nat.add (Nat.add sc16 16) (Nat.shiftLeft z 2)) 3))
        set c3:=(Nat.ble 1 z&&Nat.ble (sel(Nat.beq z 4,34,32)) (Nat.add (Nat.add sc16 16) (Nat.shiftLeft z 2)) &&
            Nat.ble 41 (Nat.add (Nat.add sc16 16) (Nat.shiftLeft z 2)) &&
            Nat.ble (Nat.land (Nat.shiftRight (fastPack idx) (Nat.add (Nat.add 7 (Nat.mul 21 z)) 14)) 127)
              (Nat.sub (Nat.add (Nat.add sc16 16) (Nat.shiftLeft z 2)) 3))
        have hset:(Nat.lor (Nat.shiftLeft (sel(c3,Nat.lor m3 (Nat.shiftLeft 1 (Nat.sub z 1)),m3)) 4)
            (sel(c2,Nat.lor m2 (Nat.shiftLeft 1 (Nat.sub z 1)),m2))).testBit (if d=2 then z - 1 else z+3)=true:=by
          rcases hd with rfl | rfl
          · simp only [↓reduceIte]
            have hw2:c2=true:=by
              dsimp only [c2];rw [Bool.and_eq_true,Bool.and_eq_true,hokP_b,hsh4]
              refine ⟨⟨rfl,Nat.ble_eq.mpr (by simpa [Nat.add_eq] using hcost)⟩,
                Nat.ble_eq.mpr (by simpa [Nat.add_eq,Nat.sub_eq,Nat.mul_eq] using htd)⟩
            apply lor_testBit_right
            rw [N8Line1Local.cond_rec,hw2];dsimp only [Bool.cond_true]
            apply lor_testBit_right
            change (1 <<< (z - 1)).testBit (z - 1)=true
            rw [Nat.testBit_shiftLeft];simp
          · simp only [show (3:ℕ)≠2 by omega,↓reduceIte]
            have hw3:c3=true:=by
              dsimp only [c3];rw [Bool.and_eq_true,Bool.and_eq_true,hokP_b,hsh4]
              refine ⟨⟨rfl,Nat.ble_eq.mpr (by simpa [Nat.add_eq] using hcost)⟩,
                Nat.ble_eq.mpr (by simpa [Nat.add_eq,Nat.sub_eq,Nat.mul_eq] using htd)⟩
            apply lor_testBit_left
            rw [N8Line1Local.cond_rec,hw3];dsimp only [Bool.cond_true]
            change ((m3 ||| (1 <<< (z - 1))) <<< 4).testBit (z+3)=true
            rw [Nat.testBit_shiftLeft,decide_eq_true (show (4:ℕ)<=z+3 by omega),Bool.true_and,
                Nat.testBit_or,Nat.testBit_shiftLeft,show z+3 - 4=z - 1 by omega]
            simp
        rw [N8Line1Local.cond_rec]
        cases Nat.ble (Nat.land (Nat.shiftRight (fastPack idx) (Nat.add 7 (Nat.mul 21 z))) 127)
            (Nat.sub (Nat.add (Nat.add sc16 16) (Nat.shiftLeft z 2)) 3)
        · exact hset
        · exact expectedFsBw8Loop_pres k (Nat.add z 1) _ _ hset
      · have hw0:Nat.ble (Nat.land (Nat.shiftRight (fastPack idx) (Nat.add 7 (Nat.mul 21 z0))) 127)
            (Nat.sub (Nat.add (Nat.add sc16 16) (Nat.shiftLeft z0 2)) 3)=true:=by
          rw [hsh4];exact Nat.ble_eq.mpr (by simpa [Nat.add_eq,Nat.sub_eq,Nat.mul_eq] using ht0 z0 (by omega))
        rw [N8Line1Local.cond_rec,hw0];dsimp only [Bool.cond_true]
        exact ih (Nat.add z0 1) _ _ (by simp only [Nat.add_eq];omega) (by simp only [Nat.add_eq];omega)
  rw [bit_test_ne_zero]
  exact hloop 5 0 0 0 (by omega) (by omega)
theorem map_relab_compose {u0 u1 w:List ℕ} (hu0:PermW 8 u0) (hu1:PermW 8 u1) (hw:PermW 8 w) :
    (w.map (relab u0)).map (relab (u1.map (relab u0)))=w.map (relab u1):=by
  rw [List.map_map]
  apply List.map_congr_left
  intro a ha
  dsimp only [Function.comp_def]
  have ha1:a∈u1:=(hu1.2.2 a).mpr ((hw.2.2 a).mp ha)
  have h1:unrelab (u1.map (relab u0)) (relab u1 a)=relab u0 a:=by
    have hidx:=List.idxOf_lt_length_of_mem ha1
    have hgt:0<relab u1 a:=by unfold relab;omega
    have hle:relab u1 a - 1<(u1.map (relab u0)).length:=by unfold relab;simpa using hidx
    unfold unrelab
    rw [getD_eq_getElem0 _ _ hle,List.getElem_map]
    have hget:u1[relab u1 a - 1]'(by unfold relab;exact hidx)=a:=by
      unfold relab;simp [List.getElem_idxOf]
    rw [hget]
  have h2:unrelab (u1.map (relab u0)) (relab (u1.map (relab u0)) (relab u0 a))=relab u0 a:=by
    have hm:relab u0 a∈u1.map (relab u0):=List.mem_map.mpr ⟨a,ha1,rfl⟩
    exact unrelab_relab hm
  have hu2:PermW 8 (u1.map (relab u0)):=hu0.map_relab hu1
  have hnd2:(u1.map (relab u0)).Nodup:=hu2.1
  have hlen2:(u1.map (relab u0)).length=8:=hu2.2.1
  have hlt1:relab u1 a - 1<8:=by unfold relab;have:=List.idxOf_lt_length_of_mem ha1;rw [hu1.2.1] at this;omega
  have hlt2:relab (u1.map (relab u0)) (relab u0 a) - 1<8:=by
    have hm:relab u0 a∈u1.map (relab u0):=List.mem_map.mpr ⟨a,ha1,rfl⟩
    have hidx2:=List.idxOf_lt_length_of_mem hm
    rw [hlen2] at hidx2
    change (u1.map (relab u0)).idxOf (relab u0 a)+1 - 1<8
    omega
  have hpos1:0<relab u1 a:=by unfold relab;omega
  have hpos2:0<relab (u1.map (relab u0)) (relab u0 a):=by unfold relab;omega
  have hge:=h2.trans h1.symm
  unfold unrelab at hge
  rw [getD_eq_getElem0 _ _ (by omega),getD_eq_getElem0 _ _ (by omega)] at hge
  have heq:=(List.Nodup.getElem_inj_iff hnd2).mp hge
  omega
theorem seedMatch_relabel {pz pd z:ℕ} {u0 y:List ℕ} {U:List (List ℕ)}
    (hu0:PermW 8 u0) (hy:PermW 8 y) (hU:∀ u∈U,PermW 8 u)
    (h:SeedMatch pz pd z y U) :
    SeedMatch pz pd z (y.map (relab u0)) (U.map (List.map (relab u0))):=by
  rcases h with ⟨u1,T,hu1,hss,hT⟩
  refine ⟨u1.map (relab u0),T,hu0.map_relab hu1,?_,?_⟩
  · rw [map_relab_compose hu0 hu1 hy];exact hss
  · intro c hc
    rcases hT c hc with ⟨w,hw,rfl⟩
    rcases List.mem_map.mp hw with ⟨u,hu,rfl⟩
    refine ⟨(u.map (relab u0)).map (relab (u1.map (relab u0))),
      List.mem_map.mpr ⟨u.map (relab u0),List.mem_map.mpr ⟨u,hu,rfl⟩,rfl⟩,?_⟩
    rw [map_relab_compose hu0 hu1 (hU u hu)]
theorem seedMatch_stepZ {pz pd z:ℕ} {y:List ℕ} {U:List (List ℕ)}
    (hy:PermW 8 y) (hU:∀ u∈U,PermW 8 u)
    (hseed:SeedMatch pz pd z y U)
    (hnew:∀ w∈pieceWords (seam5W y) 7,∀ u∈U,¬ u ~r w)
    (hpw:List.Pairwise (fun a b=>¬ a ~r b) (pieceWords (seam5W y) 7)) :
    SeedMatch pz pd (z+1) (stepZ1W y) (U++pieceWords (seam5W y) 7):=by
  rcases hseed with ⟨u0,T,hu0,hss,hT⟩
  have hpushS5_succ:∀ (k y0:ℕ) (T0:List ℕ),
      pushS5Zeros (k+1) y0 T0 =
        match pushS5Zeros k y0 T0 with
        | none=>none
        | some p=>pushPiece 7 (seam5 p.1) p.2:=by
    intro k;induction k with
    | zero =>
      intro y0 T0
      change (match pushPiece 7 (seam5 y0) T0 with | none=>none | some p=>some p) =
        pushPiece 7 (seam5 y0) T0
      cases pushPiece 7 (seam5 y0) T0<;>rfl
    | succ k' ih =>
      intro y0 T0
      change (match pushPiece 7 (seam5 y0) T0 with | none=>none | some p=>pushS5Zeros (k'+1) p.1 p.2)=_
      change _=match (match pushPiece 7 (seam5 y0) T0 with | none=>none | some p=>pushS5Zeros k' p.1 p.2) with
        | none=>none | some p=>pushPiece 7 (seam5 p.1) p.2
      cases pushPiece 7 (seam5 y0) T0 with
      | none=>rfl
      | some p=>exact ih p.1 p.2
  have hyr:=hu0.map_relab hy
  have hUr:∀ u∈U.map (List.map (relab u0)),PermW 8 u:=fun u hu=>by
    rcases List.mem_map.mp hu with ⟨u1,hu1,rfl⟩;exact hu0.map_relab (hU u1 hu1)
  have hnewR:∀ w∈pieceWords (seam5W (y.map (relab u0))) 7,
      ∀ u∈U.map (List.map (relab u0)),¬ u ~r w:=by
    intro w hw u hu
    rcases List.mem_map.mp hw with ⟨i,hi,rfl⟩
    rcases List.mem_map.mp hu with ⟨u1,hu1,rfl⟩
    rw [←map_seam5W _ _ hy.2.1,← map_pieceBlkW _ _ (permW_seam5W hy).2.1 i (List.mem_range.mp hi)]
    exact not_isRotated_map_relab hu0 (hU u1 hu1) (permW_pieceBlkW (permW_seam5W hy) (List.mem_range.mp hi))
      (hnew _ (List.mem_map.mpr ⟨i,hi,rfl⟩) u1 hu1)
  have hpwR:List.Pairwise (fun a b=>¬ a ~r b) (pieceWords (seam5W (y.map (relab u0))) 7):=by
    have heq:pieceWords (seam5W (y.map (relab u0))) 7=(pieceWords (seam5W y) 7).map (List.map (relab u0)):=by
      unfold pieceWords;rw [List.map_map]
      apply List.map_congr_left;intro i hi;dsimp only [Function.comp_def]
      rw [map_pieceBlkW _ _ (permW_seam5W hy).2.1 i (List.mem_range.mp hi),map_seam5W _ _ hy.2.1]
    rw [heq,List.pairwise_map]
    exact hpw.imp_of_mem (fun {a b} ha hb hnr=>by
      rcases List.mem_map.mp ha with ⟨i,hi,rfl⟩
      rcases List.mem_map.mp hb with ⟨j,hj,rfl⟩
      exact not_isRotated_map_relab hu0 (permW_pieceBlkW (permW_seam5W hy) (List.mem_range.mp hi))
        (permW_pieceBlkW (permW_seam5W hy) (List.mem_range.mp hj)) hnr)
  rcases pushPiece_complete (by omega) (by omega) (permW_seam5W hyr) hT hUr hnewR hpwR with ⟨T',hpp,hT'⟩
  refine ⟨u0,T',hu0,?_,?_⟩
  · unfold seedState at hss ⊢;dsimp only at hss ⊢
    split at hss
    · cases hss
    · rename_i p hp
      rw [hpushS5_succ,hss];dsimp only
      rw [seam5_enc8 hyr,hpp,map_stepZ1W _ _ hy.2.1];rfl
  · have heq:(U++pieceWords (seam5W y) 7).map (List.map (relab u0)) =
        U.map (List.map (relab u0))++pieceWords (seam5W (y.map (relab u0))) 7:=by
      rw [List.map_append];congr 1
      unfold pieceWords;rw [List.map_map]
      apply List.map_congr_left;intro i hi;dsimp only [Function.comp_def]
      rw [map_pieceBlkW _ _ (permW_seam5W hy).2.1 i (List.mem_range.mp hi),map_seam5W _ _ hy.2.1]
    rwa [heq]
theorem seedMatch_zero {p:List ℕ} {d:ℕ} {U:List (List ℕ)}
    (hd1:1<=d) (hd6:d<=6) (hp:PermW 8 p)
    (hmem:∀ w∈pieceWords p (7 - d),w∈U)
    (hpw:List.Pairwise (fun a b=>¬ a ~r b) (pieceWords p (7 - d))) :
    SeedMatch 0 d 0 ((pieceBlkW p (6 - d)).rotate 7) U:=by
  have hpr:pieceWords (List.range' 1 8) (7 - d)=(pieceWords p (7 - d)).map (List.map (relab p)):=by
    unfold pieceWords;rw [List.map_map]
    apply List.map_congr_left;intro i hi;dsimp only [Function.comp_def]
    rw [map_pieceBlkW _ _ hp.2.1 i (by have:=List.mem_range.mp hi;omega),map_relab_self hp.1,hp.2.1]
  have hpwR:List.Pairwise (fun a b=>¬ a ~r b) (pieceWords (List.range' 1 8) (7 - d)):=by
    rw [hpr,List.pairwise_map]
    exact hpw.imp_of_mem (fun {a b} ha hb hnr=>by
      rcases List.mem_map.mp ha with ⟨i,hi,rfl⟩
      rcases List.mem_map.mp hb with ⟨j,hj,rfl⟩
      exact not_isRotated_map_relab hp (permW_pieceBlkW hp (by have:=List.mem_range.mp hi;omega))
        (permW_pieceBlkW hp (by have:=List.mem_range.mp hj;omega)) hnr)
  rcases pushPiece_complete (k:=7 - d) (by omega) (by omega) permW8_range0
      (fun _ h=>False.elim (List.not_mem_nil h)) (fun _ h=>False.elim (List.not_mem_nil h))
      (fun _ _ _ h=>False.elim (List.not_mem_nil h)) hpwR with ⟨T',hpp,hT'⟩
  refine ⟨p,T',hp,?_,?_⟩
  · unfold seedState;dsimp only
    simp only [Nat.sub_eq]
    rw [←enc8_range8,hpp];dsimp only
    rw [List.map_rotate,map_pieceBlkW _ _ hp.2.1 (6 - d) (by omega),map_relab_self hp.1,hp.2.1,
        show 7 - d - 1=6 - d by omega];rfl
  · refine linv_mono hT' (fun w hw=>?_)
    rw [List.nil_append,hpr] at hw
    rcases List.mem_map.mp hw with ⟨u,hu,rfl⟩
    exact List.mem_map.mpr ⟨u,hmem u hu,rfl⟩
def zeroChainWords (y0:List ℕ) (k:ℕ):List (List ℕ):=
  ((List.range k).map (fun j=>pieceWords (seam5W (stepZPowW j y0)) 7)).flatten
def macroWords (y0:List ℕ) (z d:ℕ):List (List ℕ):=
  zeroChainWords y0 z++pieceWords (seam5W (stepZPowW z y0)) (7 - d)
theorem seedMatch_of_macro {y0:List ℕ} {z d:ℕ} {U:List (List ℕ)}
    (hz1:1<=z) (hz4:z<=4) (hd1:1<=d) (hd6:d<=6)
    (hy0:PermW 8 y0)
    (hmem:∀ w∈macroWords y0 z d,w∈U)
    (hpw:List.Pairwise (fun a b=>¬ a ~r b) (macroWords y0 z d)) :
    SeedMatch z d 0 ((pieceBlkW (seam5W (stepZPowW z y0)) (6 - d)).rotate 7) U:=by
  obtain ⟨z',rfl⟩:∃ z',z=z'+1:=⟨z - 1,by omega⟩
  set p0:=seam5W y0
  have hp0:PermW 8 p0:=permW_seam5W hy0
  have hmc:macroWords y0 (z'+1) d =
      pieceWords p0 7 ++
      (((List.range z').map (fun j=>pieceWords (seam5W (stepZPowW j (stepZ1W y0))) 7)).flatten ++
       pieceWords (seam5W (stepZPowW z' (stepZ1W y0))) (7 - d)):=by
    unfold macroWords zeroChainWords
    rw [range_succ_cons,List.map_cons,List.flatten_cons,List.append_assoc]
    simp only [stepZPowW,p0,List.map_map,Function.comp_def]
  rw [hmc] at hpw hmem
  have hpw1:=List.pairwise_append.mp hpw
  have hpw2:=List.pairwise_append.mp hpw1.2.1
  have hr0:pieceWords (List.range' 1 8) 7=(pieceWords p0 7).map (List.map (relab p0)):=by
    unfold pieceWords;rw [List.map_map]
    apply List.map_congr_left;intro i hi;dsimp only [Function.comp_def]
    rw [map_pieceBlkW _ _ hp0.2.1 i (by have:=List.mem_range.mp hi;omega),map_relab_self hp0.1,hp0.2.1]
  have hpw0R:List.Pairwise (fun a b=>¬ a ~r b) (pieceWords (List.range' 1 8) 7):=by
    rw [hr0,List.pairwise_map]
    exact hpw1.1.imp_of_mem (fun {a b} ha hb hnr=>by
      rcases List.mem_map.mp ha with ⟨i,hi,rfl⟩
      rcases List.mem_map.mp hb with ⟨j,hj,rfl⟩
      exact not_isRotated_map_relab hp0 (permW_pieceBlkW hp0 (List.mem_range.mp hi))
        (permW_pieceBlkW hp0 (List.mem_range.mp hj)) hnr)
  rcases pushPiece_complete (k:=7) (by omega) (by omega) permW8_range0
      (fun _ h=>False.elim (List.not_mem_nil h)) (fun _ h=>False.elim (List.not_mem_nil h))
      (fun _ _ _ h=>False.elim (List.not_mem_nil h)) hpw0R with ⟨T0,hpp0,hT0⟩
  set y1r:=(stepZ1W y0).map (relab p0)
  have hy1r_eq:(pieceBlkW (List.range' 1 8) 6).rotate 7=y1r:=by
    dsimp only [y1r,stepZ1W]
    rw [List.map_rotate,map_pieceBlkW _ _ hp0.2.1 6 (by omega),map_relab_self hp0.1,hp0.2.1]
  rw [hy1r_eq] at hpp0
  have hy1rP:PermW 8 y1r:=hp0.map_relab (permW_stepZ1W hy0)
  have hU0r:∀ u∈([]++pieceWords (List.range' 1 8) 7),PermW 8 u:=fun u hu=>by
    rw [List.nil_append] at hu;rcases List.mem_map.mp hu with ⟨i,hi,rfl⟩
    exact permW_pieceBlkW permW8_range0 (List.mem_range.mp hi)
  have hmapZ:∀ j,pieceWords (seam5W (stepZPowW j y1r)) 7 =
      (pieceWords (seam5W (stepZPowW j (stepZ1W y0))) 7).map (List.map (relab p0)):=by
    intro j;unfold pieceWords;rw [List.map_map]
    apply List.map_congr_left;intro i hi;dsimp only [Function.comp_def]
    have hpy:=permW_stepZPowW (permW_stepZ1W hy0) j
    rw [map_pieceBlkW _ _ (permW_seam5W hpy).2.1 i (List.mem_range.mp hi),
        map_seam5W _ _ hpy.2.1,map_stepZPowW _ j _ (permW_stepZ1W hy0).2.1]
  have hnewZ:∀ j<z',∀ s<7,∀ u∈([]++pieceWords (List.range' 1 8) 7),
      ¬ u ~r pieceBlkW (seam5W (stepZPowW j y1r)) s:=by
    intro j hj s hs u hu
    rw [List.nil_append,hr0] at hu
    rcases List.mem_map.mp hu with ⟨u0,hu0,rfl⟩
    have hmem_j:pieceBlkW (seam5W (stepZPowW j (stepZ1W y0))) s ∈
        ((List.range z').map (fun j=>pieceWords (seam5W (stepZPowW j (stepZ1W y0))) 7)).flatten:=by
      rw [List.mem_flatten]
      exact ⟨pieceWords (seam5W (stepZPowW j (stepZ1W y0))) 7,
        List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩,
        List.mem_map.mpr ⟨s,List.mem_range.mpr hs,rfl⟩⟩
    have hpy:=permW_stepZPowW (permW_stepZ1W hy0) j
    have hrel:pieceBlkW (seam5W (stepZPowW j y1r)) s =
        (pieceBlkW (seam5W (stepZPowW j (stepZ1W y0))) s).map (relab p0):=by
      rw [map_pieceBlkW _ _ (permW_seam5W hpy).2.1 s hs,
          map_seam5W _ _ hpy.2.1,map_stepZPowW _ j _ (permW_stepZ1W hy0).2.1]
    rw [hrel]
    have hu0P:PermW 8 u0:=by
      rcases List.mem_map.mp hu0 with ⟨i,hi,rfl⟩;exact permW_pieceBlkW hp0 (List.mem_range.mp hi)
    exact not_isRotated_map_relab hp0 hu0P (permW_pieceBlkW (permW_seam5W hpy) hs)
      (hpw1.2.2 u0 hu0 _ (List.mem_append_left _ hmem_j))
  have hpwZ:∀ j1<z',∀ s1<7,∀ j2<z',∀ s2<7,(j1<j2\/(j1=j2/\s1<s2)) →
      ¬ pieceBlkW (seam5W (stepZPowW j1 y1r)) s1 ~r pieceBlkW (seam5W (stepZPowW j2 y1r)) s2:=by
    intro j1 hj1 s1 hs1 j2 hj2 s2 hs2 hord
    have hpy1:=permW_stepZPowW (permW_stepZ1W hy0) j1
    have hpy2:=permW_stepZPowW (permW_stepZ1W hy0) j2
    have hr1:pieceBlkW (seam5W (stepZPowW j1 y1r)) s1 =
        (pieceBlkW (seam5W (stepZPowW j1 (stepZ1W y0))) s1).map (relab p0):=by
      rw [map_pieceBlkW _ _ (permW_seam5W hpy1).2.1 s1 hs1,map_seam5W _ _ hpy1.2.1,map_stepZPowW _ j1 _ (permW_stepZ1W hy0).2.1]
    have hr2:pieceBlkW (seam5W (stepZPowW j2 y1r)) s2 =
        (pieceBlkW (seam5W (stepZPowW j2 (stepZ1W y0))) s2).map (relab p0):=by
      rw [map_pieceBlkW _ _ (permW_seam5W hpy2).2.1 s2 hs2,map_seam5W _ _ hpy2.2.1,map_stepZPowW _ j2 _ (permW_stepZ1W hy0).2.1]
    rw [hr1,hr2]
    refine not_isRotated_map_relab hp0 (permW_pieceBlkW (permW_seam5W hpy1) hs1)
      (permW_pieceBlkW (permW_seam5W hpy2) hs2) ?_
    rw [List.pairwise_flatten] at hpw2
    rcases hord with hlt | ⟨rfl,hslt⟩
    · have hp_rel:=List.pairwise_iff_getElem.mp hpw2.1.2 j1 j2 (by simp;omega) (by simp;omega) hlt
      simp only [List.getElem_map,List.getElem_range] at hp_rel
      exact hp_rel _ (List.mem_map.mpr ⟨s1,List.mem_range.mpr hs1,rfl⟩)
        _ (List.mem_map.mpr ⟨s2,List.mem_range.mpr hs2,rfl⟩)
    · have hmemL:pieceWords (seam5W (stepZPowW j1 (stepZ1W y0))) 7 ∈
          (List.range z').map (fun j=>pieceWords (seam5W (stepZPowW j (stepZ1W y0))) 7):=
        List.mem_map.mpr ⟨j1,List.mem_range.mpr hj1,rfl⟩
      have hpw_in:=hpw2.1.1 _ hmemL
      have:=List.pairwise_iff_getElem.mp hpw_in s1 s2 (by simp [pieceWords];omega) (by simp [pieceWords];omega) hslt
      simpa [pieceWords] using this
  rcases pushS5Zeros_complete z' y1r T0 ([]++pieceWords (List.range' 1 8) 7) hy1rP hT0 hU0r hnewZ hpwZ with ⟨T1,hps1,hT1⟩
  set yzr:=stepZPowW z' y1r
  have hyzrP:PermW 8 yzr:=permW_stepZPowW hy1rP z'
  have hyzr_eq:yzr=(stepZPowW z' (stepZ1W y0)).map (relab p0):=by
    dsimp only [yzr,y1r];rw [map_stepZPowW _ z' _ (permW_stepZ1W hy0).2.1]
  have hU1r:∀ u∈([]++pieceWords (List.range' 1 8) 7 ++
      ((List.range z').map (fun j=>pieceWords (seam5W (stepZPowW j y1r)) 7)).flatten),PermW 8 u:=by
    intro u hu;rcases List.mem_append.mp hu with h | h
    · exact hU0r u h
    · rcases List.mem_flatten.mp h with ⟨L,hL,huL⟩
      rcases List.mem_map.mp hL with ⟨j,hj,rfl⟩
      rcases List.mem_map.mp huL with ⟨s,hs,rfl⟩
      exact permW_pieceBlkW (permW_seam5W (permW_stepZPowW hy1rP j)) (List.mem_range.mp hs)
  have hpyz:=permW_stepZPowW (permW_stepZ1W hy0) z'
  have hmapD:pieceWords (seam5W yzr) (7 - d)=(pieceWords (seam5W (stepZPowW z' (stepZ1W y0))) (7 - d)).map (List.map (relab p0)):=by
    unfold pieceWords;rw [List.map_map]
    apply List.map_congr_left;intro i hi;dsimp only [Function.comp_def]
    rw [hyzr_eq,map_pieceBlkW _ _ (permW_seam5W hpyz).2.1 i (by have:=List.mem_range.mp hi;omega),map_seam5W _ _ hpyz.2.1]
  have hnewD:∀ w∈pieceWords (seam5W yzr) (7 - d),
      ∀ u∈([]++pieceWords (List.range' 1 8) 7 ++
        ((List.range z').map (fun j=>pieceWords (seam5W (stepZPowW j y1r)) 7)).flatten),¬ u ~r w:=by
    intro w hw u hu
    rw [hmapD] at hw;rcases List.mem_map.mp hw with ⟨w0,hw0,rfl⟩
    have hw0P:PermW 8 w0:=by
      rcases List.mem_map.mp hw0 with ⟨i,hi,rfl⟩
      exact permW_pieceBlkW (permW_seam5W hpyz) (by have:=List.mem_range.mp hi;omega)
    rcases List.mem_append.mp hu with h | h
    · rw [List.nil_append,hr0] at h;rcases List.mem_map.mp h with ⟨u0,hu0,rfl⟩
      have hu0P:PermW 8 u0:=by
        rcases List.mem_map.mp hu0 with ⟨i,hi,rfl⟩;exact permW_pieceBlkW hp0 (List.mem_range.mp hi)
      exact not_isRotated_map_relab hp0 hu0P hw0P (hpw1.2.2 u0 hu0 w0 (List.mem_append_right _ hw0))
    · rcases List.mem_flatten.mp h with ⟨L,hL,huL⟩
      rcases List.mem_map.mp hL with ⟨j,hj,rfl⟩
      rw [hmapZ j] at huL;rcases List.mem_map.mp huL with ⟨u0,hu0,rfl⟩
      have hu0P:PermW 8 u0:=by
        rcases List.mem_map.mp hu0 with ⟨i,hi,rfl⟩
        exact permW_pieceBlkW (permW_seam5W (permW_stepZPowW (permW_stepZ1W hy0) j)) (List.mem_range.mp hi)
      have hu0m:u0∈((List.range z').map (fun j=>pieceWords (seam5W (stepZPowW j (stepZ1W y0))) 7)).flatten:=
        List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨j,hj,rfl⟩,hu0⟩
      exact not_isRotated_map_relab hp0 hu0P hw0P (hpw2.2.2 u0 hu0m w0 hw0)
  have hpwD:List.Pairwise (fun a b=>¬ a ~r b) (pieceWords (seam5W yzr) (7 - d)):=by
    rw [hmapD,List.pairwise_map]
    exact hpw2.2.1.imp_of_mem (fun {a b} ha hb hnr=>by
      rcases List.mem_map.mp ha with ⟨i,hi,rfl⟩
      rcases List.mem_map.mp hb with ⟨j,hj,rfl⟩
      exact not_isRotated_map_relab hp0 (permW_pieceBlkW (permW_seam5W hpyz) (by have:=List.mem_range.mp hi;omega))
        (permW_pieceBlkW (permW_seam5W hpyz) (by have:=List.mem_range.mp hj;omega)) hnr)
  rcases pushPiece_complete (k:=7 - d) (by omega) (by omega) (permW_seam5W hyzrP) hT1 hU1r hnewD hpwD with ⟨T2,hpp2,hT2⟩
  refine ⟨p0,T2,hp0,?_,?_⟩
  · unfold seedState;dsimp only
    simp only [Nat.sub_eq]
    rw [←enc8_range8,hpp0];dsimp only
    rw [hps1];dsimp only
    rw [seam5_enc8 hyzrP,hpp2];dsimp only
    rw [hyzr_eq,show 7 - d - 1=6 - d by omega,List.map_rotate]
    have hstep_eq:stepZPowW (z'+1) y0=stepZPowW z' (stepZ1W y0):=rfl
    rw [hstep_eq,map_pieceBlkW _ _ (permW_seam5W hpyz).2.1 (6 - d) (by omega),map_seam5W _ _ hpyz.2.1];rfl
  · refine linv_mono hT2 (fun w hw=>?_)
    rw [List.nil_append] at hw
    rcases List.mem_append.mp hw with h01 | h2
    · rcases List.mem_append.mp h01 with h0 | h1
      · rw [hr0] at h0;rcases List.mem_map.mp h0 with ⟨u,hu,rfl⟩
        exact List.mem_map.mpr ⟨u,hmem u (List.mem_append_left _ hu),rfl⟩
      · rcases List.mem_flatten.mp h1 with ⟨L,hL,huL⟩
        rcases List.mem_map.mp hL with ⟨j,hj,rfl⟩
        rw [hmapZ j] at huL;rcases List.mem_map.mp huL with ⟨u,hu,rfl⟩
        exact List.mem_map.mpr ⟨u,hmem u (List.mem_append_right _ (List.mem_append_left _
          (List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨j,hj,rfl⟩,hu⟩))),rfl⟩
    · rw [hmapD] at h2;rcases List.mem_map.mp h2 with ⟨u,hu,rfl⟩
      exact List.mem_map.mpr ⟨u,hmem u (List.mem_append_right _ (List.mem_append_right _ hu)),rfl⟩
theorem fastPack_props {pz pd z:ℕ} (hpz:pz<=4) (hpd1:1<=pd) (hpd6:pd<=6) (hz:z<=4) :
    let idx:=pz*6+(pd - 1)
    let fp:=fastPack idx
    let lp:=locMinPack (pz*30+(pd - 1)*5+z)
    let off:=7+21*z
    Nat.land (Nat.shiftRight fp off) 127=Nat.land (Nat.shiftRight lp 245) 127 ∧
    Nat.land (Nat.shiftRight fp (off+7)) 127=Nat.land (Nat.shiftRight lp 259) 127 ∧
    Nat.land (Nat.shiftRight fp (off+14)) 127=Nat.land (Nat.shiftRight lp 266) 127 ∧
    (0<Nat.land fp 127->∀ ek<6,∀ d ≤ 6,
      (ek≠5\/(d≠0/\d≠2/\d≠3)) →
      Nat.land fp 127+4*z<=Nat.land (Nat.shiftRight lp (7*(7*ek+d))) 127):=by
  have hidx:pz*6+(pd - 1)<30:=by omega
  have hfe:=fastPack_entry_ok hidx
  unfold checkFastEntry at hfe;dsimp only at hfe
  have hdiv:Nat.div (pz*6+(pd - 1)) 6=pz:=show (pz*6+(pd - 1)) / 6=pz by omega
  have hmod:Nat.add (Nat.mod (pz*6+(pd - 1)) 6) 1=pd:=show (pz*6+(pd - 1))%6+1=pd by omega
  rw [hdiv,hmod] at hfe
  simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Bool.and_eq_true] at hfe
  have hkey_eq:∀ z',30*pz+(5*(pd - 1)+z')=pz*30+(pd - 1)*5+z':=fun z'=>by omega
  have hcz:(let lp:=locMinPack (pz*30+(pd - 1)*5+z)
      let fp:=fastPack (pz*6+(pd - 1))
      let lim:=Nat.land fp 127
      let off:=7+21*z
      (Nat.beq (Nat.land (Nat.shiftRight fp off) 127) (Nat.land (Nat.shiftRight lp 245) 127) &&
       Nat.beq (Nat.land (Nat.shiftRight fp (off+7)) 127) (Nat.land (Nat.shiftRight lp 259) 127) &&
       Nat.beq (Nat.land (Nat.shiftRight fp (off+14)) 127) (Nat.land (Nat.shiftRight lp 266) 127)) &&
      @Nat.rec (fun _=>ℕ->Bool) (fun _=>true)
        (fun _ ih m =>
          sel(Nat.beq lim 0||Nat.beq m 35||Nat.beq m 37||Nat.beq m 38,true,
            Nat.ble (lim+4*z) (Nat.land (Nat.shiftRight lp (7*m)) 127)) &&
          ih (m+1)) 42 0)=true:=by
    have hz5:z=0\/z=1\/z=2\/z=3\/z=4:=by omega
    rcases hz5 with rfl | rfl | rfl | rfl | rfl
    · simpa only [Bool.and_eq_true,hkey_eq] using hfe.1.1.1.1.2
    · simpa only [Bool.and_eq_true,hkey_eq] using hfe.1.1.1.2
    · simpa only [Bool.and_eq_true,hkey_eq] using hfe.1.1.2
    · simpa only [Bool.and_eq_true,hkey_eq] using hfe.1.2
    · simpa only [Bool.and_eq_true,hkey_eq] using hfe.2
  simp only [Bool.and_eq_true] at hcz
  refine ⟨Nat.eq_of_beq_eq_true hcz.1.1.1,Nat.eq_of_beq_eq_true hcz.1.1.2,Nat.eq_of_beq_eq_true hcz.1.2,?_⟩
  intro hlim ek hek d hd hnf
  have h1:=nat_rec_range (P:=fun m =>
    sel(Nat.beq (Nat.land (fastPack (pz*6+(pd - 1))) 127) 0||Nat.beq m 35||Nat.beq m 37||Nat.beq m 38,true,
      Nat.ble (Nat.land (fastPack (pz*6+(pd - 1))) 127+4*z)
        (Nat.land (Nat.shiftRight (locMinPack (pz*30+(pd - 1)*5+z)) (7*m)) 127)))
    42 0 (7*ek+d) hcz.2 (by omega) (by omega)
  have hne35:7*ek+d≠35:=by omega
  have hne37:7*ek+d≠37:=by omega
  have hne38:7*ek+d≠38:=by omega
  have hcond:(Nat.beq (Nat.land (fastPack (pz*6+(pd - 1))) 127) 0 ||
      Nat.beq (7*ek+d) 35||Nat.beq (7*ek+d) 37||Nat.beq (7*ek+d) 38)=false:=by
    rw [beq_false_ne (by omega),beq_false_ne hne35,beq_false_ne hne37,beq_false_ne hne38];rfl
  rw [N8Line1Local.cond_rec,hcond] at h1
  exact Nat.le_of_ble_eq_true h1
theorem fastMax_props {idx sc:ℕ} (hidx:idx<30) (hsc:sc<fastMax idx) :
    let fp:=fastPack idx
    fastMax idx<=Nat.land fp 127 ∧
    fastMax idx<=Nat.land (Nat.shiftRight fp 14) 127 ∧
    fastMax idx<=Nat.land (Nat.shiftRight fp 21) 127 ∧
    ∃ j<5,sc+4*j<Nat.land (Nat.shiftRight fp (7+21*j)) 127:=by
  have hfm:=fastMax_entry_ok hidx
  unfold checkFastMaxEntry at hfm;dsimp only at hfm
  simp only [Bool.and_eq_true] at hfm
  refine ⟨Nat.le_of_ble_eq_true hfm.1.1.1,Nat.le_of_ble_eq_true hfm.1.1.2,
    Nat.le_of_ble_eq_true hfm.1.2,?_⟩
  have hsc_ok:=nat_rec_range (fastMax idx) 0 sc hfm.2 (by omega) (by omega)
  simp only [Bool.or_eq_true] at hsc_ok
  rcases hsc_ok with (((h0 | h1) | h2) | h3) | h4
  · exact ⟨0,by omega,Nat.le_of_ble_eq_true h0⟩
  · exact ⟨1,by omega,Nat.le_of_ble_eq_true h1⟩
  · exact ⟨2,by omega,Nat.le_of_ble_eq_true h2⟩
  · exact ⟨3,by omega,Nat.le_of_ble_eq_true h3⟩
  · exact ⟨4,by omega,Nat.le_of_ble_eq_true h4⟩
def stepZ_D_W (z d:ℕ) (y:List ℕ):List ℕ:=
  (pieceBlkW (seam5W (stepZPowW z y)) (6 - d)).rotate 7
theorem permW_stepZ_D_W {y:List ℕ} (hy:PermW 8 y) (z:ℕ) {d:ℕ} (hd:d<=6) :
    PermW 8 (stepZ_D_W z d y):=
  (permW_pieceBlkW (permW_seam5W (permW_stepZPowW hy z)) (by omega)).rotate 7
theorem map_stepZ_D_W (f:ℕ->ℕ) (y:List ℕ) (hy:y.length=8) (z:ℕ) {d:ℕ} (hd:d<=6) :
    (stepZ_D_W z d y).map f=stepZ_D_W z d (y.map f):=by
  unfold stepZ_D_W
  have hlen1:(stepZPowW z y).length=8:=by
    induction z generalizing y with
    | zero=>exact hy
    | succ z' ih =>
      apply ih;unfold stepZ1W
      rw [List.length_rotate]
      have hs:(seam5W y).length=8:=by
        match y,hy with | [_,_,_,_,_,_,_,_],_=>rfl
      have:∀ k,(pieceBlkW (seam5W y) k).length=8:=fun k=>by
        induction k with
        | zero=>exact hs
        | succ k' ihk =>
          change (doorW ((pieceBlkW (seam5W y) k').rotate 7)).length=8
          have hr:((pieceBlkW (seam5W y) k').rotate 7).length=8:=by rw [List.length_rotate];exact ihk
          match (pieceBlkW (seam5W y) k').rotate 7,hr with | [_,_,_,_,_,_,_,_],_=>rfl
      exact this 6
  have hlen2:(seam5W (stepZPowW z y)).length=8:=by
    match stepZPowW z y,hlen1 with | [_,_,_,_,_,_,_,_],_=>rfl
  rw [List.map_rotate,map_pieceBlkW _ _ hlen2 (6 - d) (by omega),map_seam5W _ _ hlen1,map_stepZPowW _ z y hy]
def zeroChainPieces (y0:List ℕ) (k:ℕ):List (List (List ℕ)):=
  (List.range k).map (fun j=>pieceWords (seam5W (stepZPowW j y0)) 7)
def macroPieces (y0:List ℕ) (z d:ℕ):List (List (List ℕ)):=
  zeroChainPieces y0 z++[pieceWords (seam5W (stepZPowW z y0)) (7 - d)]
theorem zeroChainPieces_flatten (y0:List ℕ) (k:ℕ) :
    (zeroChainPieces y0 k).flatten=zeroChainWords y0 k:=rfl
theorem macroPieces_flatten (y0:List ℕ) (z d:ℕ) :
    (macroPieces y0 z d).flatten=macroWords y0 z d:=by
  simp [macroPieces,macroWords,zeroChainPieces,zeroChainWords]
theorem fastMode_decompose {pz pd sc20:ℕ} {y:List ℕ} {U:List (List ℕ)} {Ps:List (List (List ℕ))}
    (hpz:pz<=4) (hpd1:1<=pd) (hpd6:pd<=6)
    (hsc:sc20<fastMax (pz*6+(pd - 1)))
    (hy:PermW 8 y) (hU:∀ u∈U,PermW 8 u)
    (hseed:SeedMatch pz pd 0 y U)
    (hloc:LocChain 56 y U sc20 2 0 Ps) :
    ∃ z,∃ d,∃ rest:List (List (List ℕ)),1 ≤ z/\z ≤ 4/\(d=2\/d=3) ∧
      (∀ w∈macroWords y z d,∀ u∈U,¬ u ~r w) ∧
      List.Pairwise (fun a b=>¬ a ~r b) (macroWords y z d) ∧
      Nat.land (Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft (pz*6+(pd - 1)) 6) sc20) 3)) 255)
        (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))≠0 ∧
      Ps=macroPieces y z d++rest ∧
      LocChain 56 (stepZ_D_W z d y) (U++macroWords y z d) (sc20+4*z+4 - 9*d) 2 0 rest:=by
  set idx:=pz*6+(pd - 1)
  have hidx:idx<30:=by omega
  have hfm27:fastMax idx<=27:=fastMax_le_27 hidx
  have ⟨hlim,ht20,ht30,j_dead,hj5,hjdead⟩:=fastMax_props hidx hsc
  have hlim_pos:0<Nat.land (fastPack idx) 127:=by omega
  have hdesc:∀ (k:ℕ) (z:ℕ) (rest0:List (List (List ℕ))),
      z+k=5 →
      (∀ j<z,Nat.land (Nat.shiftRight (fastPack idx) (7+21*j)) 127 ≤ sc20+4*j) →
      (∀ w∈zeroChainWords y z,∀ u∈U,¬ u ~r w) →
      List.Pairwise (fun a b=>¬ a ~r b) (zeroChainWords y z) →
      SeedMatch pz pd z (stepZPowW z y) (U++zeroChainWords y z) →
      LocChain 56 (stepZPowW z y) (U++zeroChainWords y z) (sc20+4*z) (if z=0 then 2 else 0) z rest0 →
      ∃ z',∃ d,∃ rest:List (List (List ℕ)),1 ≤ z'/\z' ≤ 4/\(d=2\/d=3) ∧
        (∀ w∈macroWords y z' d,∀ u∈U,¬ u ~r w) ∧
        List.Pairwise (fun a b=>¬ a ~r b) (macroWords y z' d) ∧
        Nat.land (expectedFsFwd8 idx sc20) (Nat.shiftLeft 1 (if d=2 then z' - 1 else z'+3))≠0 ∧
        zeroChainPieces y z++rest0=macroPieces y z' d++rest ∧
        LocChain 56 (stepZ_D_W z' d y) (U++macroWords y z' d) (sc20+4*z'+4 - 9*d) 2 0 rest:=by
    intro k;induction k with
    | zero =>
      intro z _ hzk ht0 _ _ _ _
      have hz5:z=5:=by omega
      subst hz5
      have:=ht0 j_dead hj5
      omega
    | succ k ih =>
      intro z rest0 hzk ht0 hnewZ hpwZ hseedZ hlocZ
      have hz4:z<=4:=by omega
      have hyz:PermW 8 (stepZPowW z y):=permW_stepZPowW hy z
      have hUz:∀ u∈U++zeroChainWords y z,PermW 8 u:=by
        intro u hu;rcases List.mem_append.mp hu with h | h
        · exact hU u h
        · rcases List.mem_flatten.mp h with ⟨L,hL,huL⟩
          rcases List.mem_map.mp hL with ⟨j,hj,rfl⟩
          rcases List.mem_map.mp huL with ⟨s,hs,rfl⟩
          exact permW_pieceBlkW (permW_seam5W (permW_stepZPowW hy j)) (List.mem_range.mp hs)
      have hf_cond:(z=0->(if z=0 then 2 else 0)=1\/(if z=0 then 2 else 0)=2) ∧
          (1<=z->(if z=0 then 2 else 0)=0):=by
        constructor<;>intro h<;>simp [h];omega
      have ⟨ht0_eq,ht2_eq,ht3_eq,hnf⟩:=fastPack_props hpz hpd1 hpd6 hz4
      generalize hfz_def:(if z=0 then 2 else 0)=fz at hlocZ hf_cond
      cases hlocZ with
      | done h62=>omega
      | @step0 _ _ _ _ _ ek P rest hek hP hnewP hpwP hs5 hf1 hz5 hnext =>
        have hthr:=locMinPack_of_loc56 hpz hpd1 hpd6 hz4 hek (by omega:0<=6) hf_cond hyz hUz hseedZ
          (LocChain.step0 hek hP hnewP hpwP hs5 hf1 hz5 hnext) hP (by omega)
        have hek5:ek=5:=by
          by_contra hne
          have hge:=hnf hlim_pos ek hek 0 (by omega) (Or.inl hne)
          have hle:=Nat.le_trans hge hthr
          dsimp only [idx] at hlim hsc;omega
        subst hek5
        have ht0z:Nat.land (Nat.shiftRight (fastPack idx) (7+21*z)) 127<=sc20+4*z:=by
          rw [ht0_eq];exact hthr
        have hP_eq:P=pieceWords (seam5W (stepZPowW z y)) 7:=hP
        have hzc_succ:zeroChainWords y (z+1)=zeroChainWords y z++P:=by
          unfold zeroChainWords
          rw [List.range_succ,List.map_append,List.map_singleton,List.flatten_append,List.flatten_singleton,hP_eq]
        have hzp_succ:zeroChainPieces y (z+1)=zeroChainPieces y z++[P]:=by
          unfold zeroChainPieces;rw [List.range_succ,List.map_append,List.map_singleton,hP_eq]
        have hnewZ':∀ w∈zeroChainWords y (z+1),∀ u∈U,¬ u ~r w:=by
          rw [hzc_succ];intro w hw u hu
          rcases List.mem_append.mp hw with h | h
          · exact hnewZ w h u hu
          · exact hnewP w h u (List.mem_append_left _ hu)
        have hpwZ':List.Pairwise (fun a b=>¬ a ~r b) (zeroChainWords y (z+1)):=by
          rw [hzc_succ,List.pairwise_append]
          refine ⟨hpwZ,hpwP,fun a ha b hb=>hnewP b hb a (List.mem_append_right _ ha)⟩
        have hstep1:stepZ1W (stepZPowW z y)=stepZPowW (z+1) y:=by
          have:∀ n (w:List ℕ),stepZ1W (stepZPowW n w)=stepZPowW (n+1) w:=fun n=>by
            induction n with | zero=>intro w;rfl | succ n' ihn=>intro w;exact ihn (stepZ1W w)
          exact this z y
        have hseed':SeedMatch pz pd (z+1) (stepZPowW (z+1) y) (U++zeroChainWords y (z+1)):=by
          rw [←hstep1,hzc_succ,hP_eq,← List.append_assoc]
          exact seedMatch_stepZ hyz hUz hseedZ (hP_eq▸hnewP) (hP_eq▸hpwP)
        have hnext':LocChain 56 (stepZPowW (z+1) y) (U++zeroChainWords y (z+1))
            (sc20+4*(z+1)) (if z+1=0 then 2 else 0) (z+1) rest:=by
          rw [hzc_succ,← List.append_assoc,show sc20+4*(z+1)=sc20+4*z+4 by omega,
              show (if z+1=0 then 2 else 0)=0 by simp]
          have hgl:(pieceBlkW (seam8W (stepZPowW z y) 5) 6).rotate 7=stepZPowW (z+1) y:=hstep1
          rwa [←hgl]
        rcases ih (z+1) rest (by omega) (fun j hj=>by by_cases hjz:j=z;subst hjz;exact ht0z;exact ht0 j (by omega))
            hnewZ' hpwZ' hseed' hnext' with ⟨z',d,rest',hz1',hz4',hd',hnew',hpw',hbit',hps',hloc'⟩
        refine ⟨z',d,rest',hz1',hz4',hd',hnew',hpw',hbit',?_,hloc'⟩
        simpa [hzp_succ,List.append_assoc] using hps'
      | @stepPos _ _ _ _ _ ek d P rest hek hdpos hd hP hnewP hpwP hcost hf0 hnext =>
        have hthr:=locMinPack_of_loc56 hpz hpd1 hpd6 hz4 hek hd hf_cond hyz hUz hseedZ
          (LocChain.stepPos hek hdpos hd hP hnewP hpwP hcost hf0 hnext) hP (by omega)
        have hek5_d:ek=5/\(d=2\/d=3):=by
          by_contra hbad
          have hcond:ek≠5\/(d≠0/\d≠2/\d≠3):=by
            by_cases h5:ek=5
            · right;refine ⟨by omega,?_,?_⟩<;>intro h<;>exact hbad ⟨h5,by simp [h]⟩
            · exact Or.inl h5
          have hge:=hnf hlim_pos ek hek d hd hcond
          have hle:=Nat.le_trans hge hthr
          dsimp only [idx] at hlim hsc;omega
        rcases hek5_d with ⟨rfl,rfl | rfl⟩
        · have hz1:1<=z:=by
            by_contra h0';have hz0:z=0:=by omega
            subst hz0;rw [ht2_eq] at ht20
            change Nat.land (Nat.shiftRight (locMinPack (pz*30+(pd - 1)*5+0)) 259) 127<=sc20+4*0 at hthr
            dsimp only [idx] at ht20 hsc;omega
          have hokP:(if 2<=z then 29 else 27)<=sc20+4*z:=by
            have hfz0:fz=0:=by rw [←hfz_def];simp [show z≠0 by omega]
            have:=(hf0 hfz0).1
            split_ifs at this ⊢<;>omega
          have hc27:(if (2:ℕ)=2 then 27 else 36)<=sc20+4*z:=by
            simp only [↓reduceIte];have:minNscM1 2=12:=rfl;omega
          have htd:Nat.land (Nat.shiftRight (fastPack idx) (7+21*z+(if (2:ℕ)=2 then 7 else 14))) 127<=sc20+4*z:=by
            simp only [↓reduceIte];rw [ht2_eq];exact hthr
          have hbit:=expectedFsFwd8_bit_set hz1 hz4 (Or.inl rfl) ht0 hokP hc27 htd
          have hmw:macroWords y z 2=zeroChainWords y z++P:=by unfold macroWords;rw [hP];rfl
          refine ⟨z,2,rest,hz1,hz4,Or.inl rfl,?_,?_,hbit,?_,?_⟩
          · rw [hmw];intro w hw u hu
            rcases List.mem_append.mp hw with h | h;exact hnewZ w h u hu;exact hnewP w h u (List.mem_append_left _ hu)
          · rw [hmw,List.pairwise_append]
            exact ⟨hpwZ,hpwP,fun a ha b hb=>hnewP b hb a (List.mem_append_right _ ha)⟩
          · unfold macroPieces;rw [hP,List.append_assoc];rfl
          · rw [hmw,← List.append_assoc]
            simpa [stepZ_D_W,seam5W,show (if fz=0 then (if 2<=2 then 2 else 1) else (if 2<=2 then 2 else fz))=2 by by_cases h:fz=0<;>simp [h]] using hnext
        · have hz1:1<=z:=by
            by_contra h0';have hz0:z=0:=by omega
            subst hz0;rw [ht3_eq] at ht30
            change Nat.land (Nat.shiftRight (locMinPack (pz*30+(pd - 1)*5+0)) 266) 127<=sc20+4*0 at hthr
            dsimp only [idx] at ht30 hsc;omega
          have hokP:(if 2<=z then 29 else 27)<=sc20+4*z:=by
            have hfz0:fz=0:=by rw [←hfz_def];simp [show z≠0 by omega]
            have:=(hf0 hfz0).1
            split_ifs at this ⊢<;>omega
          have hc36:(if (3:ℕ)=2 then 27 else 36)<=sc20+4*z:=by
            simp only [show (3:ℕ)≠2 by omega,↓reduceIte];have:minNscM1 3=12:=rfl;omega
          have htd:Nat.land (Nat.shiftRight (fastPack idx) (7+21*z+(if (3:ℕ)=2 then 7 else 14))) 127<=sc20+4*z:=by
            simp only [show (3:ℕ)≠2 by omega,↓reduceIte];rw [ht3_eq];exact hthr
          have hbit:=expectedFsFwd8_bit_set hz1 hz4 (Or.inr rfl) ht0 hokP hc36 htd
          have hmw:macroWords y z 3=zeroChainWords y z++P:=by unfold macroWords;rw [hP];rfl
          refine ⟨z,3,rest,hz1,hz4,Or.inr rfl,?_,?_,hbit,?_,?_⟩
          · rw [hmw];intro w hw u hu
            rcases List.mem_append.mp hw with h | h;exact hnewZ w h u hu;exact hnewP w h u (List.mem_append_left _ hu)
          · rw [hmw,List.pairwise_append]
            exact ⟨hpwZ,hpwP,fun a ha b hb=>hnewP b hb a (List.mem_append_right _ ha)⟩
          · unfold macroPieces;rw [hP,List.append_assoc];rfl
          · rw [hmw,← List.append_assoc]
            simpa [stepZ_D_W,seam5W,show (if fz=0 then (if 2<=3 then 2 else 1) else (if 2<=3 then 2 else fz))=2 by by_cases h:fz=0<;>simp [h]] using hnext
  rcases hdesc 5 0 Ps rfl (fun _ h=>by omega) (fun _ h=>False.elim (List.not_mem_nil h)) List.Pairwise.nil
      (by simpa [zeroChainWords,stepZPowW] using hseed) (by simpa [zeroChainWords,stepZPowW] using hloc) with
    ⟨z,d,rest,hz1,hz4,hd,hnew,hpw,hbit,hps,hnext⟩
  refine ⟨z,d,rest,hz1,hz4,hd,hnew,hpw,?_,by simpa [zeroChainPieces] using hps,hnext⟩
  rw [fsLut8_eq hidx (by omega)];exact hbit
theorem stepZ_D_W_enc8 {y:List ℕ} (hy:PermW 8 y) :
    enc8 (stepZ_D_W 1 2 y)=stepZ1D2 (enc8 y) ∧
    enc8 (stepZ_D_W 1 3 y)=stepZ1D3 (enc8 y) ∧
    enc8 (stepZ_D_W 2 2 y)=stepZ2D2 (enc8 y) ∧
    enc8 (stepZ_D_W 2 3 y)=stepZ2D3 (enc8 y) ∧
    enc8 (stepZ_D_W 3 2 y)=stepZ3D2 (enc8 y) ∧
    enc8 (stepZ_D_W 3 3 y)=stepZ3D3 (enc8 y) ∧
    enc8 (stepZ_D_W 4 2 y)=stepZ4D2 (enc8 y) ∧
    enc8 (stepZ_D_W 4 3 y)=stepZ4D3 (enc8 y):=by
  have h:=stepZ_D_enc8 hy
  exact ⟨h.1.symm,h.2.1.symm,h.2.2.1.symm,h.2.2.2.1.symm,
    h.2.2.2.2.1.symm,h.2.2.2.2.2.1.symm,h.2.2.2.2.2.2.1.symm,h.2.2.2.2.2.2.2.symm⟩
theorem packMacroEnt_eq_off (y z d:ℕ) (hy:y<2^24) (hz1:1<=z) (hz4:z<=4) (hd:d=2\/d=3) :
    packMacroEnt y z (7 - d) (inv32 y) =
      Nat.lor (Nat.shiftLeft (inv32 y) 32)
        (Nat.lor (Nat.shiftLeft (Nat.add (Nat.shiftLeft z 3) (7 - d)) 24) y):=by
  unfold packMacroEnt
  apply congrArg (Nat.lor (Nat.shiftLeft (inv32 y) 32))
  have h1:Nat.lor (Nat.shiftLeft (7 - d) 24) y=(7 - d)*2^24+y:=lor_shiftLeft_add0 hy
  have h2:Nat.lor (Nat.shiftLeft z 27) ((7 - d)*2^24+y)=z*2^27+((7 - d)*2^24+y):=
    lor_shiftLeft_add0 (by omega)
  have h3:Nat.lor (Nat.shiftLeft (Nat.add (Nat.shiftLeft z 3) (7 - d)) 24) y =
      (Nat.add (Nat.shiftLeft z 3) (7 - d))*2^24+y:=lor_shiftLeft_add0 hy
  rw [h1,h2,h3,shiftLeft_eq_mul0]
  have h27:2^27=2^3*2^24:=by decide
  rw [h27];simp only [Nat.add_eq];omega
theorem macro_ent_valid {y:List ℕ} {U:List (List ℕ)} {z d:ℕ}
    (hy:PermW 8 y) (hz1:1<=z) (hz4:z<=4) (hd:d=2\/d=3) :
    EntValid (packMacroEnt (enc8 y) z (7 - d) (inv32 (enc8 y))) (U++macroWords y z d):=by
  refine packMacroEnt_valid hy (by omega) (by omega) (fun h hb hh hhb=>?_)
  by_cases hlt:h<z
  · simp only [hlt,↓reduceIte] at hhb
    apply List.mem_append_right;apply List.mem_append_left
    exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨h,List.mem_range.mpr hlt,rfl⟩,
      List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩⟩
  · have heq:h=z:=by omega
    subst heq;simp only [Nat.lt_irrefl,↓reduceIte] at hhb
    apply List.mem_append_right;apply List.mem_append_right
    exact List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩
theorem macro_entColl_contra {anc km z d:ℕ} {y:List ℕ} {U:List (List ℕ)}
    (hy:PermW 8 y) (hU:∀ u∈U,PermW 8 u) (hanc:EntValid anc U)
    (hz1:1<=z) (hz4:z<=4) (hd:d=2\/d=3)
    (hnew:∀ w∈macroWords y z d,∀ u∈U,¬ u ~r w)
    (hcoll:EntCollFast anc (enc8 y) km)
    (hclear:Nat.land km (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))=0):False:=by
  refine entCollFast_contra hy hanc hU hcoll hz1 hz4 hd hclear (fun h hh s hs u hu=>?_)
  by_cases hlt:h<z
  · simp only [hlt,↓reduceIte] at hs
    exact hnew _ (List.mem_append_left _ (List.mem_flatten.mpr
      ⟨_,List.mem_map.mpr ⟨h,List.mem_range.mpr hlt,rfl⟩,List.mem_map.mpr ⟨s,List.mem_range.mpr hs,rfl⟩⟩)) u hu
  · have heq:h=z:=by omega
    subst heq;simp only [Nat.lt_irrefl,↓reduceIte] at hs
    exact hnew _ (List.mem_append_right _ (List.mem_map.mpr ⟨s,List.mem_range.mpr hs,rfl⟩)) u hu
theorem safeMac_contra :
    ∀ (fuel:ℕ) {pz pd sc20 hist:ℕ} {y:List ℕ} {U:List (List ℕ)} {Ps:List (List (List ℕ))},
      pz<=4->1<=pd->pd<=6->sc20<64 →
      PermW 8 y->(∀ u∈U,PermW 8 u)->HistValid hist U →
      SeedMatch pz pd 0 y U →
      LocChain 56 y U sc20 2 0 Ps →
      SafeMac fuel (Nat.lor (Nat.shiftLeft (pz*6+(pd - 1)) 6) sc20) (enc8 y) hist →
      False
  | 0,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h=>False.elim h
  | fuel+1,pz,pd,sc20,hist,y,U,Ps,hpz,hpd1,hpd6,hsc64,hy,hU,hH,hseed,hloc,hsafe=>by
    set idx:=pz*6+(pd - 1)
    have hst_eq:Nat.lor (Nat.shiftLeft idx 6) sc20=idx*64+sc20:=by
      have:Nat.lor (Nat.shiftLeft idx 6) sc20=idx*2^6+sc20:=by
        apply Nat.eq_of_testBit_eq;intro i
        change ((idx <<< 6) ||| sc20).testBit i=(idx*2^6+sc20).testBit i
        rw [Nat.testBit_or,Nat.testBit_shiftLeft]
        by_cases hi:i<6
        · have hge:¬ 6<=i:=by omega
          simp only [hge,decide_false,Bool.false_and,Bool.false_or]
          simp only [Nat.testBit_eq_decide_div_mod_eq]
          have hpow:2^6=2^i*(2*2^(6 - i - 1)):=by
            rw [←Nat.pow_succ',← Nat.pow_add];congr 1;omega
          have hdiv:(idx*2^6+sc20) / 2^i=2*(idx*2^(6 - i - 1))+sc20 / 2^i:=by
            have hmul:idx*2^6=2^i*(2*(idx*2^(6 - i - 1))):=by
              rw [hpow,← Nat.mul_assoc,Nat.mul_comm idx (2^i),Nat.mul_assoc]
              congr 1;rw [←Nat.mul_assoc,Nat.mul_comm idx 2,Nat.mul_assoc]
            rw [hmul,Nat.mul_add_div (Nat.pow_pos (by omega))]
          rw [hdiv,Nat.mul_add_mod]
        · have hge:6<=i:=by omega
          have hsf:sc20.testBit i=false:=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show sc20<2^6 by omega) (Nat.pow_le_pow_right (by omega) hge))
          simp only [hge,decide_true,Bool.true_and,hsf,Bool.or_false,Nat.testBit_eq_decide_div_mod_eq]
          have hpow:2^i=2^6*2^(i - 6):=by rw [←Nat.pow_add,Nat.add_sub_of_le hge]
          rw [hpow,← Nat.div_div_eq_div_mul,Nat.mul_comm idx (2^6),
              Nat.mul_add_div (Nat.pow_pos (by omega)),Nat.div_eq_of_lt hsc64,Nat.add_zero]
      simpa using this
    have hland63:Nat.land (Nat.lor (Nat.shiftLeft idx 6) sc20) 63=sc20:=by
      rw [hst_eq,show (63:ℕ)=2^6 - 1 by decide,land_pow_sub_one0];omega
    have hshr6:Nat.shiftRight (Nat.lor (Nat.shiftLeft idx 6) sc20) 6=idx:=by
      rw [hst_eq,shiftRight_eq_div0];omega
    unfold SafeMac at hsafe;dsimp only at hsafe
    rw [hland63,hshr6] at hsafe
    rcases hsafe with ⟨hfm,hbody⟩
    have hfm27:fastMax idx<=27:=fastMax_le_27 (by omega)
    rcases fastMode_decompose hpz hpd1 hpd6 hfm hy hU hseed hloc with
      ⟨z,d,rest,hz1,hz4,hd,hnew,hpw,hm8_bit,_,hnext⟩
    have hst_add:Nat.add (Nat.shiftLeft idx 6) sc20=Nat.lor (Nat.shiftLeft idx 6) sc20:=by
      rw [hst_eq,shiftLeft_eq_mul0];simp only [Nat.add_eq];omega
    rw [hst_add] at hm8_bit
    have hstep_child:SafeMacChild (SafeMac fuel) sc20 (enc8 y) hist z d->False:=by
      intro hch
      have hU':∀ u∈U++macroWords y z d,PermW 8 u:=by
        intro u hu;rcases List.mem_append.mp hu with h | h
        · exact hU u h
        · rcases List.mem_append.mp h with hz' | hd'
          · rcases List.mem_flatten.mp hz' with ⟨L,hL,huL⟩
            rcases List.mem_map.mp hL with ⟨j,_,rfl⟩
            rcases List.mem_map.mp huL with ⟨s,hs,rfl⟩
            exact permW_pieceBlkW (permW_seam5W (permW_stepZPowW hy j)) (List.mem_range.mp hs)
          · rcases List.mem_map.mp hd' with ⟨s,hs,rfl⟩
            exact permW_pieceBlkW (permW_seam5W (permW_stepZPowW hy z)) (by have:=List.mem_range.mp hs;omega)
      have hH':HistValid (pushHist (packMacroEnt (enc8 y) z (7 - d) (inv32 (enc8 y))) hist) (U++macroWords y z d):=
        histValid_pushHist (packMacroEnt_lt hy (by omega) (by omega))
          (macro_ent_valid hy hz1 hz4 hd) (histValid_mono hH (fun u hu=>List.mem_append_left _ hu))
      have hseed':SeedMatch z d 0 (stepZ_D_W z d y) (U++macroWords y z d):=
        seedMatch_of_macro hz1 hz4 (by omega) (by omega) hy (fun w hw=>List.mem_append_right _ hw) hpw
      have hsd:=stepZ_D_W_enc8 hy
      have hhy:enc8 y<2^24:=enc8_lt_of_permW hy
      rw [packMacroEnt_eq_off _ _ _ hhy hz1 hz4 hd] at hH'
      have hz_cases:z=1\/z=2\/z=3\/z=4:=by omega
      have hmake_st:∀ nidx nsc,nsc<64->nidx*64+nsc=Nat.lor (Nat.shiftLeft nidx 6) nsc:=by
        intro nidx nsc hnsc
        rw [lor_shiftLeft_add0 (show nsc<2^6 by omega)];omega
      rcases hz_cases with rfl | rfl | rfl | rfl<;>rcases hd with rfl | rfl
      · unfold SafeMacChild at hch;dsimp only at hch
        simp only [Nat.sub_eq,Nat.add_eq] at hch
        rw [show (448:ℕ)=(1*6+(2 - 1))*64 by rfl,hmake_st _ _ (by omega),← hsd.1] at hch
        exact safeMac_contra fuel (by omega) (by omega) (by omega) (by omega) (permW_stepZ_D_W hy 1 (by omega))
          hU' hH' hseed' (by simpa [show sc20+4*1+4 - 9*2=sc20 - 10 by omega] using hnext) hch
      · unfold SafeMacChild at hch;dsimp only at hch
        simp only [Nat.sub_eq,Nat.add_eq] at hch
        rw [show (512:ℕ)=(1*6+(3 - 1))*64 by rfl,hmake_st _ _ (by omega),← hsd.2.1] at hch
        exact safeMac_contra fuel (by omega) (by omega) (by omega) (by omega) (permW_stepZ_D_W hy 1 (by omega))
          hU' hH' hseed' (by simpa [show sc20+4*1+4 - 9*3=sc20 - 19 by omega] using hnext) hch
      · unfold SafeMacChild at hch;dsimp only at hch
        simp only [Nat.sub_eq,Nat.add_eq] at hch
        rw [show (832:ℕ)=(2*6+(2 - 1))*64 by rfl,hmake_st _ _ (by omega),← hsd.2.2.1] at hch
        exact safeMac_contra fuel (by omega) (by omega) (by omega) (by omega) (permW_stepZ_D_W hy 2 (by omega))
          hU' hH' hseed' (by simpa [show sc20+4*2+4 - 9*2=sc20 - 6 by omega] using hnext) hch
      · unfold SafeMacChild at hch;dsimp only at hch
        simp only [Nat.sub_eq,Nat.add_eq] at hch
        rw [show (896:ℕ)=(2*6+(3 - 1))*64 by rfl,hmake_st _ _ (by omega),← hsd.2.2.2.1] at hch
        exact safeMac_contra fuel (by omega) (by omega) (by omega) (by omega) (permW_stepZ_D_W hy 2 (by omega))
          hU' hH' hseed' (by simpa [show sc20+4*2+4 - 9*3=sc20 - 15 by omega] using hnext) hch
      · unfold SafeMacChild at hch;dsimp only at hch
        simp only [Nat.sub_eq,Nat.add_eq] at hch
        rw [show (1216:ℕ)=(3*6+(2 - 1))*64 by rfl,hmake_st _ _ (by omega),← hsd.2.2.2.2.1] at hch
        exact safeMac_contra fuel (by omega) (by omega) (by omega) (by omega) (permW_stepZ_D_W hy 3 (by omega))
          hU' hH' hseed' (by simpa [show sc20+4*3+4 - 9*2=sc20 - 2 by omega] using hnext) hch
      · unfold SafeMacChild at hch;dsimp only at hch
        simp only [Nat.sub_eq,Nat.add_eq] at hch
        rw [show (1280:ℕ)=(3*6+(3 - 1))*64 by rfl,hmake_st _ _ (by omega),← hsd.2.2.2.2.2.1] at hch
        exact safeMac_contra fuel (by omega) (by omega) (by omega) (by omega) (permW_stepZ_D_W hy 3 (by omega))
          hU' hH' hseed' (by simpa [show sc20+4*3+4 - 9*3=sc20 - 11 by omega] using hnext) hch
      · unfold SafeMacChild at hch;dsimp only at hch
        simp only [Nat.add_eq] at hch
        rw [show (1600:ℕ)=(4*6+(2 - 1))*64 by rfl,hmake_st _ _ (by omega),← hsd.2.2.2.2.2.2.1] at hch
        exact safeMac_contra fuel (by omega) (by omega) (by omega) (by omega) (permW_stepZ_D_W hy 4 (by omega))
          hU' hH' hseed' (by simpa [show sc20+4*4+4 - 9*2=sc20+2 by omega] using hnext) hch
      · unfold SafeMacChild at hch;dsimp only at hch
        simp only [Nat.sub_eq,Nat.add_eq] at hch
        rw [show (1664:ℕ)=(4*6+(3 - 1))*64 by rfl,hmake_st _ _ (by omega),← hsd.2.2.2.2.2.2.2] at hch
        exact safeMac_contra fuel (by omega) (by omega) (by omega) (by omega) (permW_stepZ_D_W hy 4 (by omega))
          hU' hH' hseed' (by simpa [show sc20+4*4+4 - 9*3=sc20 - 7 by omega] using hnext) hch
    have hmask_elim:∀ m,Nat.land m (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))≠0 →
        SafeMacMask (SafeMac fuel) m sc20 (enc8 y) hist->False:=by
      intro m hmb hmk
      have hz_cases:z=1\/z=2\/z=3\/z=4:=by omega
      rcases hz_cases with rfl | rfl | rfl | rfl<;>rcases hd with rfl | rfl
      · exact hstep_child (hmk.1 hmb)
      · exact hstep_child (hmk.2.1 hmb)
      · exact hstep_child (hmk.2.2.1 hmb)
      · exact hstep_child (hmk.2.2.2.1 hmb)
      · exact hstep_child (hmk.2.2.2.2.1 hmb)
      · exact hstep_child (hmk.2.2.2.2.2.1 hmb)
      · exact hstep_child (hmk.2.2.2.2.2.2.1 hmb)
      · exact hstep_child (hmk.2.2.2.2.2.2.2 hmb)
    rcases hbody with hm0 | hmk | ⟨md,km,hcoll,hmk⟩
    · rw [hm0] at hm8_bit;exact hm8_bit (Nat.zero_and _)
    · exact hmask_elim _ hm8_bit hmk
    · set b:=Nat.shiftLeft 1 (if d=2 then z - 1 else z+3)
      by_cases hkm:Nat.land km b=0
      · have hanc_ne:=entCollFast_anc_ne_zero hcoll
        exact macro_entColl_contra hy hU (hH md hanc_ne) hz1 hz4 hd hnew hcoll hkm
      · have hboth:Nat.land (Nat.land (Nat.land (Nat.shiftRight fsLut8
            (Nat.shiftLeft (Nat.lor (Nat.shiftLeft idx 6) sc20) 3)) 255) km) b≠0:=by
          have hkm':Nat.land km (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))≠0:=hkm
          dsimp only [b]
          rw [bit_test_ne_zero] at hm8_bit hkm' ⊢
          change (_ &&& km).testBit _=true
          rw [Nat.testBit_and,hm8_bit,hkm'];rfl
        exact hmask_elim _ hboth hmk
inductive MacSuffix:ℕ->ℕ->List ℕ->List (List ℕ)->Prop
  | nil {y U}:MacSuffix 0 0 y U
  | snoc {len code y0 y1 U0 U1 sym} :
      sym<8 →
      PermW 8 y0 →
      MacSuffix len code y0 U0 →
      y1=stepZ_D_W (sym / 2+1) (sym%2+2) y0 →
      (∀ u∈U0,u∈U1) →
      (∀ w∈macroWords y0 (sym / 2+1) (sym%2+2),w∈U1) →
      List.Pairwise (fun a b=>¬ a ~r b) (macroWords y0 (sym / 2+1) (sym%2+2)) →
      MacSuffix (len+1) (code*8+sym) y1 U1
theorem macSuffix_mono {len code:ℕ} {y:List ℕ} {U1 U2:List (List ℕ)}
    (h:MacSuffix len code y U1) (hsub:∀ u∈U1,u∈U2):MacSuffix len code y U2:=by
  cases h with
  | nil=>exact MacSuffix.nil
  | snoc hsym hy0 hp hy1 hU hmw hpw =>
    exact MacSuffix.snoc hsym hy0 hp hy1 (fun u hu=>hsub u (hU u hu)) (fun w hw=>hsub w (hmw w hw)) hpw
theorem macSuffix_trunc :
    ∀ {len code:ℕ} {y:List ℕ} {U:List (List ℕ)},
      MacSuffix len code y U →
      ∀ ln ≤ len,MacSuffix ln (code%8^ln) y U:=by
  intro len code y U h
  induction h with
  | nil =>
    intro ln hln
    have h0:ln=0:=by omega
    subst h0;exact MacSuffix.nil
  | @snoc len code y0 y1 U0 U1 sym hsym hy0 hp hy1 hU hmw hpw ih =>
    intro ln hln
    cases ln with
    | zero=>rw [Nat.pow_zero,Nat.mod_one];exact MacSuffix.nil
    | succ ln' =>
      have hmod:(code*8+sym)%8^(ln'+1)=(code%8^ln')*8+sym:=by
        rw [Nat.pow_succ]
        have h1:code=code / 8^ln'*8^ln'+code%8^ln':=(Nat.div_add_mod' code (8^ln')).symm
        have hlt:code%8^ln'*8+sym<8^ln'*8:=by
          have:=Nat.mod_lt code (Nat.pow_pos (by omega:0<8) (n:=ln'));omega
        conv_lhs=>rw [h1,Nat.add_mul,Nat.mul_assoc,Nat.add_assoc]
        rw [Nat.mul_add_mod_of_lt hlt]
      rw [hmod]
      exact MacSuffix.snoc hsym hy0 (ih ln' (by omega)) hy1 hU hmw hpw
theorem macSuffix_last_seed {len code:ℕ} {y:List ℕ} {U:List (List ℕ)}
    (hlen:0<len) (h:MacSuffix len code y U) :
    let sym:=Nat.land code 7
    SeedMatch (sym / 2+1) (sym%2+2) 0 y U:=by
  cases h with
  | nil=>omega
  | @snoc len' code' y0 y1 U0 U1 sym hsym hy0 _ hy1 _ hmw hpw =>
    have hsym_eq:Nat.land (code'*8+sym) 7=sym:=by
      rw [show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];omega
    dsimp only;rw [hsym_eq,hy1]
    exact seedMatch_of_macro (by omega) (by omega) (by omega) (by omega) hy0 hmw hpw
theorem enc8_relab_seam5W {y:List ℕ} (hy:PermW 8 y) :
    enc8 (y.map (relab (seam5W y)))=yMacStart:=by
  have hrel_at:∀ (l:List ℕ) (hnd:l.Nodup) (i:ℕ) (hi:i<l.length),
      relab l l[i]=i+1:=fun l=>by
    induction l with
    | nil=>intro _ _ hi;simp at hi
    | cons x xs ih =>
      intro hnd i hi
      rcases List.nodup_cons.mp hnd with ⟨hxn,hnd'⟩
      cases i with
      | zero=>simp [relab]
      | succ j =>
        have hj:j<xs.length:=by simpa using hi
        have hne:xs[j]≠x:=fun h=>hxn (h▸List.getElem_mem hj)
        have hbeq:(x == xs[j])=false:=_root_.beq_false_of_ne hne.symm
        unfold relab;simp only [List.getElem_cons_succ,List.idxOf_cons,hbeq,Bool.false_eq_true,↓reduceIte]
        have:=ih hnd' j hj;unfold relab at this;omega
  rcases permW8_decomp hy with ⟨b0,b1,b2,b3,b4,b5,b6,b7,_,_,_,_,_,_,_,_,hy_eq,_,_⟩
  have hnd:(seam5W y).Nodup:=(permW_seam5W hy).1
  rw [hy_eq] at hnd ⊢
  set s:=seam5W [b0+1,b1+1,b2+1,b3+1,b4+1,b5+1,b6+1,b7+1]
  have r3:relab s (b3+1)=1:=hrel_at s hnd 0 (by simp [s,seam5W,seam8W])
  have r4:relab s (b4+1)=2:=hrel_at s hnd 1 (by simp [s,seam5W,seam8W])
  have r5:relab s (b5+1)=3:=hrel_at s hnd 2 (by simp [s,seam5W,seam8W])
  have r6:relab s (b6+1)=4:=hrel_at s hnd 3 (by simp [s,seam5W,seam8W])
  have r7:relab s (b7+1)=5:=hrel_at s hnd 4 (by simp [s,seam5W,seam8W])
  have r2:relab s (b2+1)=6:=hrel_at s hnd 5 (by simp [s,seam5W,seam8W])
  have r1:relab s (b1+1)=7:=hrel_at s hnd 6 (by simp [s,seam5W,seam8W])
  have r0:relab s (b0+1)=8:=hrel_at s hnd 7 (by simp [s,seam5W,seam8W])
  have hmap:[b0+1,b1+1,b2+1,b3+1,b4+1,b5+1,b6+1,b7+1].map (relab s) =
      [8,7,6,1,2,3,4,5]:=by simp only [List.map_cons,List.map_nil,r0,r1,r2,r3,r4,r5,r6,r7]
  rw [hmap];decide
theorem buildMacPat_of_macSuffix :
    ∀ {len code:ℕ} {y:List ℕ} {U:List (List ℕ)},
      PermW 8 y->MacSuffix len code y U →
      ∃ u0,PermW 8 u0 ∧
        (buildMacPat len code).1=enc8 (y.map (relab u0)) ∧
        HistValid (buildMacPat len code).2 (U.map (List.map (relab u0))):=by
  intro len code y U hy h
  induction h with
  | @nil y U =>
    refine ⟨seam5W y,permW_seam5W hy,?_,histValid_zero _⟩
    exact (enc8_relab_seam5W hy).symm
  | @snoc len code y0 y1 U0 U1 sym hsym hy0 hp hy1 hU hmw hpw ih =>
    rcases ih hy0 with ⟨u0,hu0,hy0_eq,hH0⟩
    refine ⟨u0,hu0,?_,?_⟩
    · have hshr:Nat.shiftRight (code*8+sym) 3=code:=by rw [shiftRight_eq_div0];omega
      have hland:Nat.land (code*8+sym) 7=sym:=by
        rw [show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];omega
      unfold buildMacPat;dsimp only
      rw [hshr,hland,hy0_eq,hy1]
      have hy0r:=hu0.map_relab hy0
      have hsd:=stepZ_D_W_enc8 hy0r
      have hmap:(stepZ_D_W (sym / 2+1) (sym%2+2) y0).map (relab u0) =
          stepZ_D_W (sym / 2+1) (sym%2+2) (y0.map (relab u0)):=
        map_stepZ_D_W _ _ hy0.2.1 _ (by omega)
      rw [hmap]
      have hs8:sym=0\/sym=1\/sym=2\/sym=3\/sym=4\/sym=5\/sym=6\/sym=7:=by omega
      rcases hs8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hsd.1.symm
      · exact hsd.2.1.symm
      · exact hsd.2.2.1.symm
      · exact hsd.2.2.2.1.symm
      · exact hsd.2.2.2.2.1.symm
      · exact hsd.2.2.2.2.2.1.symm
      · exact hsd.2.2.2.2.2.2.1.symm
      · exact hsd.2.2.2.2.2.2.2.symm
    · have hshr:Nat.shiftRight (code*8+sym) 3=code:=by rw [shiftRight_eq_div0];omega
      have hland:Nat.land (code*8+sym) 7=sym:=by
        rw [show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];omega
      unfold buildMacPat;dsimp only
      rw [hshr,hland,hy0_eq]
      have hy0r:=hu0.map_relab hy0
      have hH0':HistValid (buildMacPat len code).2 (U1.map (List.map (relab u0))):=
        histValid_mono hH0 (fun w hw=>by
          rcases List.mem_map.mp hw with ⟨u,hu,rfl⟩;exact List.mem_map.mpr ⟨u,hU u hu,rfl⟩)
      have hent:EntValid (packMacroEnt (enc8 (y0.map (relab u0))) (sym / 2+1) (7 - (sym%2+2))
          (inv32 (enc8 (y0.map (relab u0))))) (U1.map (List.map (relab u0))):=by
        refine packMacroEnt_valid hy0r (by omega) (by omega) (fun h hb hh hhb=>?_)
        by_cases hlt:h<sym / 2+1
        · simp only [hlt,↓reduceIte] at hhb
          have hpy:=permW_stepZPowW hy0 h
          have hrel:pieceBlkW (seam5W (stepZPowW h (y0.map (relab u0)))) hb =
              (pieceBlkW (seam5W (stepZPowW h y0)) hb).map (relab u0):=by
            rw [map_pieceBlkW _ _ (permW_seam5W hpy).2.1 hb hhb,map_seam5W _ _ hpy.2.1,map_stepZPowW _ h y0 hy0.2.1]
          rw [hrel]
          exact List.mem_map.mpr ⟨_,hmw _ (List.mem_append_left _ (List.mem_flatten.mpr
            ⟨_,List.mem_map.mpr ⟨h,List.mem_range.mpr hlt,rfl⟩,List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩⟩)),rfl⟩
        · have heq:h=sym / 2+1:=by omega
          subst heq;simp only [Nat.lt_irrefl,↓reduceIte] at hhb
          have hpy:=permW_stepZPowW hy0 (sym / 2+1)
          have hrel:pieceBlkW (seam5W (stepZPowW (sym / 2+1) (y0.map (relab u0)))) hb =
              (pieceBlkW (seam5W (stepZPowW (sym / 2+1) y0)) hb).map (relab u0):=by
            rw [map_pieceBlkW _ _ (permW_seam5W hpy).2.1 hb (by omega),map_seam5W _ _ hpy.2.1,map_stepZPowW _ _ y0 hy0.2.1]
          rw [hrel]
          exact List.mem_map.mpr ⟨_,hmw _ (List.mem_append_right _ (List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩)),rfl⟩
      have hpush:=histValid_pushHist (packMacroEnt_lt hy0r (by omega) (by omega)) hent hH0'
      rw [packMacroEnt_eq_off _ _ _ (enc8_lt_of_permW hy0r) (by omega) (by omega) (by omega)] at hpush
      have hs8:sym=0\/sym=1\/sym=2\/sym=3\/sym=4\/sym=5\/sym=6\/sym=7:=by omega
      rcases hs8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl<;>exact hpush
theorem dfaTrans_at {q a:ℕ} (hq:q<dfaNStates) (ha:a<8):checkOneTrans q a=true:=by
  have hrange:∀ start cnt,start ≤ q->q<start+cnt->checkTransRange start cnt=true->checkOneTrans q a=true:=by
    intro start cnt h1 h2 hchk
    unfold checkTransRange at hchk
    have hall:=nat_rec_range (P:=fun q' =>
      checkOneTrans q' 0&&checkOneTrans q' 1&&checkOneTrans q' 2&&checkOneTrans q' 3 &&
      checkOneTrans q' 4&&checkOneTrans q' 5&&checkOneTrans q' 6&&checkOneTrans q' 7) cnt start q hchk h1 h2
    simp only [Bool.and_eq_true] at hall
    have ha8:a=0\/a=1\/a=2\/a=3\/a=4\/a=5\/a=6\/a=7:=by omega
    rcases ha8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hall.1.1.1.1.1.1.1
    · exact hall.1.1.1.1.1.1.2
    · exact hall.1.1.1.1.1.2
    · exact hall.1.1.1.1.2
    · exact hall.1.1.1.2
    · exact hall.1.1.2
    · exact hall.1.2
    · exact hall.2
  have hq':q<16383:=hq
  by_cases h1:q<8192
  · by_cases h2:q<4096
    · by_cases h3:q<2048
      · by_cases h4:q<1024
        · exact hrange 0 1024 (by omega) (by omega) dfaTrans_ok_0
        · exact hrange 1024 1024 (by omega) (by omega) dfaTrans_ok_1
      · by_cases h4:q<3072
        · exact hrange 2048 1024 (by omega) (by omega) dfaTrans_ok_2
        · exact hrange 3072 1024 (by omega) (by omega) dfaTrans_ok_3
    · by_cases h3:q<6144
      · by_cases h4:q<5120
        · exact hrange 4096 1024 (by omega) (by omega) dfaTrans_ok_4
        · exact hrange 5120 1024 (by omega) (by omega) dfaTrans_ok_5
      · by_cases h4:q<7168
        · exact hrange 6144 1024 (by omega) (by omega) dfaTrans_ok_6
        · exact hrange 7168 1024 (by omega) (by omega) dfaTrans_ok_7
  · by_cases h2:q<12288
    · by_cases h3:q<10240
      · by_cases h4:q<9216
        · exact hrange 8192 1024 (by omega) (by omega) dfaTrans_ok_8
        · exact hrange 9216 1024 (by omega) (by omega) dfaTrans_ok_9
      · by_cases h4:q<11264
        · exact hrange 10240 1024 (by omega) (by omega) dfaTrans_ok_10
        · exact hrange 11264 1024 (by omega) (by omega) dfaTrans_ok_11
    · by_cases h3:q<14336
      · by_cases h4:q<13312
        · exact hrange 12288 1024 (by omega) (by omega) dfaTrans_ok_12
        · exact hrange 13312 1024 (by omega) (by omega) dfaTrans_ok_13
      · by_cases h4:q<15360
        · exact hrange 14336 1024 (by omega) (by omega) dfaTrans_ok_14
        · exact hrange 15360 1023 (by omega) (by omega) dfaTrans_ok_15
theorem dfaMinSc_at {q:ℕ} (hq:q<dfaNStates):checkOneMinSc q=true:=by
  have hrange:∀ start cnt,start ≤ q->q<start+cnt->checkMinScRange start cnt=true->checkOneMinSc q=true:=
    fun start cnt h1 h2 hchk=>by unfold checkMinScRange at hchk;exact nat_rec_range cnt start q hchk h1 h2
  have hq':q<16383:=hq
  by_cases h1:q<8192
  · by_cases h2:q<4096
    · by_cases h3:q<2048
      · by_cases h4:q<1024
        · exact hrange 0 1024 (by omega) (by omega) dfaMinSc_ok_0
        · exact hrange 1024 1024 (by omega) (by omega) dfaMinSc_ok_1
      · by_cases h4:q<3072
        · exact hrange 2048 1024 (by omega) (by omega) dfaMinSc_ok_2
        · exact hrange 3072 1024 (by omega) (by omega) dfaMinSc_ok_3
    · by_cases h3:q<6144
      · by_cases h4:q<5120
        · exact hrange 4096 1024 (by omega) (by omega) dfaMinSc_ok_4
        · exact hrange 5120 1024 (by omega) (by omega) dfaMinSc_ok_5
      · by_cases h4:q<7168
        · exact hrange 6144 1024 (by omega) (by omega) dfaMinSc_ok_6
        · exact hrange 7168 1024 (by omega) (by omega) dfaMinSc_ok_7
  · by_cases h2:q<12288
    · by_cases h3:q<10240
      · by_cases h4:q<9216
        · exact hrange 8192 1024 (by omega) (by omega) dfaMinSc_ok_8
        · exact hrange 9216 1024 (by omega) (by omega) dfaMinSc_ok_9
      · by_cases h4:q<11264
        · exact hrange 10240 1024 (by omega) (by omega) dfaMinSc_ok_10
        · exact hrange 11264 1024 (by omega) (by omega) dfaMinSc_ok_11
    · by_cases h3:q<14336
      · by_cases h4:q<13312
        · exact hrange 12288 1024 (by omega) (by omega) dfaMinSc_ok_12
        · exact hrange 13312 1024 (by omega) (by omega) dfaMinSc_ok_13
      · by_cases h4:q<15360
        · exact hrange 14336 1024 (by omega) (by omega) dfaMinSc_ok_14
        · exact hrange 15360 1023 (by omega) (by omega) dfaMinSc_ok_15
theorem patLut_at {pi:ℕ} (hpi:pi<dfaNPats) :
    ∃ p∈allPats,
      patLutProbe pi=Nat.lor (Nat.shiftLeft p.msc 53) (Nat.lor (Nat.shiftLeft p.len 48) p.code) ∧
      SafeMacPat 28 p:=by
  have hall_ok:∀ p∈allPats,SafeMacPat 28 p:=by
    intro p hp;unfold allPats at hp
    rcases List.mem_append.mp hp with h0 | h1
    · exact checkMacPat_sound 28 p (pats_0_all_ok p h0)
    · exact checkMacPat_sound 28 p (pats_1_all_ok p h1)
  have hwalk:∀ (i:ℕ) (L:List MacPat),
      checkPatLutList i L=true->i<=pi->pi < i+L.length →
      ∃ p∈L,patLutProbe pi=Nat.lor (Nat.shiftLeft p.msc 53) (Nat.lor (Nat.shiftLeft p.len 48) p.code):=by
    intro i L;induction L generalizing i with
    | nil=>intro _ h1 h2;simp at h2;omega
    | cons p rest ih =>
      intro hchk h1 h2
      unfold checkPatLutList at hchk;simp only [Bool.and_eq_true] at hchk
      by_cases heq:pi=i
      · subst heq;exact ⟨p,List.mem_cons_self,Nat.eq_of_beq_eq_true hchk.1⟩
      · rcases ih (i+1) hchk.2 (by omega) (by simp at h2;omega) with ⟨q,hq,hpe⟩
        exact ⟨q,List.mem_cons_of_mem p hq,hpe⟩
  have hlen:∀ (i:ℕ) (L:List MacPat),checkPatLutList i L=true->i+L.length=dfaNPats:=by
    intro i L;induction L generalizing i with
    | nil=>intro h;unfold checkPatLutList at h;simpa using Nat.eq_of_beq_eq_true h
    | cons p rest ih =>
      intro h;unfold checkPatLutList at h;simp only [Bool.and_eq_true] at h
      have:=ih (i+1) h.2;simp;omega
  have hlenAll:allPats.length=dfaNPats:=by have:=hlen 0 allPats patLut_ok;omega
  rcases hwalk 0 allPats patLut_ok (by omega) (by omega) with ⟨p,hp,hpe⟩
  exact ⟨p,hp,hpe,hall_ok p hp⟩
def DfaInv (e19:ℕ) (y:List ℕ) (U:List (List ℕ)):Prop:=
  let q:=Nat.land e19 16383
  q<dfaNStates ∧
  Nat.shiftRight e19 14=dfaMinSc q ∧
  MacSuffix (Nat.shiftRight (dfaWord q) 48) (Nat.land (dfaWord q) 0xffffffffffff) y U
theorem dfaInv_zero (y:List ℕ) (U:List (List ℕ)):DfaInv 0 y U:=by
  unfold DfaInv;dsimp only
  have hq:Nat.land 0 16383=0:=rfl
  have hms:Nat.shiftRight 0 14=0:=rfl
  rw [hq,hms,dfaRoot_ok.1,dfaRoot_ok.2]
  exact ⟨by decide,rfl,MacSuffix.nil⟩
theorem dfaInv_mono {e19:ℕ} {y:List ℕ} {U1 U2:List (List ℕ)}
    (h:DfaInv e19 y U1) (hsub:∀ u∈U1,u∈U2):DfaInv e19 y U2:=
  ⟨h.1,h.2.1,macSuffix_mono h.2.2 hsub⟩
theorem dfaInv_step {e19 a:ℕ} {y0 y1:List ℕ} {U0 U1:List (List ℕ)}
    (ha:a<8) (hy0:PermW 8 y0) (hinv:DfaInv e19 y0 U0)
    (hy1:y1=stepZ_D_W (a / 2+1) (a%2+2) y0)
    (hU:∀ u∈U0,u∈U1)
    (hmw:∀ w∈macroWords y0 (a / 2+1) (a%2+2),w∈U1)
    (hpw:List.Pairwise (fun a b=>¬ a ~r b) (macroWords y0 (a / 2+1) (a%2+2))) :
    DfaInv (dfaStep a (Nat.land e19 16383)) y1 U1:=by
  have htr:=dfaTrans_at hinv.1 ha
  unfold checkOneTrans at htr;dsimp only at htr
  simp only [Bool.and_eq_true] at htr
  rcases htr with ⟨⟨⟨hnq,hms⟩,hln⟩,hcn⟩
  refine ⟨Nat.le_of_ble_eq_true hnq,Nat.eq_of_beq_eq_true hms,?_⟩
  have hms1:MacSuffix (Nat.shiftRight (dfaWord (Nat.land e19 16383)) 48+1)
      (Nat.land (dfaWord (Nat.land e19 16383)) 0xffffffffffff*8+a) y1 U1:=
    MacSuffix.snoc ha hy0 hinv.2.2 hy1 hU hmw hpw
  have htrunc:=macSuffix_trunc hms1 _ (Nat.le_of_ble_eq_true hln)
  have hcn_eq:Nat.land (dfaWord (Nat.land (dfaStep a (Nat.land e19 16383)) 16383)) 0xffffffffffff =
      (Nat.land (dfaWord (Nat.land e19 16383)) 0xffffffffffff*8+a) %
        8^Nat.shiftRight (dfaWord (Nat.land (dfaStep a (Nat.land e19 16383)) 16383)) 48:=by
    rw [←Nat.eq_of_beq_eq_true hcn]
    have hlor:Nat.lor (Nat.shiftLeft (Nat.land (dfaWord (Nat.land e19 16383)) 0xffffffffffff) 3) a =
        Nat.land (dfaWord (Nat.land e19 16383)) 0xffffffffffff*8+a:=by
      have ha8:a<2^3:=by omega
      apply Nat.eq_of_testBit_eq;intro i
      change ((_ <<< 3) ||| a).testBit i=(_*8+a).testBit i
      rw [Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases hi:i<3
      · have hge:¬ 3<=i:=by omega
        simp only [hge,decide_false,Bool.false_and,Bool.false_or,Nat.testBit_eq_decide_div_mod_eq]
        have hpow:8=2^i*(2*2^(3 - i - 1)):=by
          have:i=0\/i=1\/i=2:=by omega
          rcases this with rfl | rfl | rfl<;>decide
        have hdiv:(Nat.land (dfaWord (Nat.land e19 16383)) 0xffffffffffff*8+a) / 2^i =
            2*(Nat.land (dfaWord (Nat.land e19 16383)) 0xffffffffffff*2^(3 - i - 1))+a / 2^i:=by
          have hmul:Nat.land (dfaWord (Nat.land e19 16383)) 0xffffffffffff*8 =
              2^i*(2*(Nat.land (dfaWord (Nat.land e19 16383)) 0xffffffffffff*2^(3 - i - 1))):=by
            conv_lhs=>rw [hpow]
            rw [←Nat.mul_assoc,Nat.mul_comm _ (2^i),Nat.mul_assoc]
            congr 1;rw [←Nat.mul_assoc,Nat.mul_comm _ 2,Nat.mul_assoc]
          rw [hmul,Nat.mul_add_div (Nat.pow_pos (by omega))]
        rw [hdiv,Nat.mul_add_mod]
      · have hge:3<=i:=by omega
        have haf:a.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le ha8 (Nat.pow_le_pow_right (by omega) hge))
        simp only [hge,decide_true,Bool.true_and,haf,Bool.or_false,Nat.testBit_eq_decide_div_mod_eq]
        have hpow:2^i=2^3*2^(i - 3):=by rw [←Nat.pow_add,Nat.add_sub_of_le hge]
        rw [hpow,← Nat.div_div_eq_div_mul,show (8:ℕ)=2^3 by decide,
            Nat.mul_comm _ (2^3),Nat.mul_add_div (Nat.pow_pos (by omega)),Nat.div_eq_of_lt ha8,Nat.add_zero]
    simp only [Nat.sub_eq,Nat.mul_eq]
    rw [hlor,shiftLeft_eq_mul0,Nat.one_mul,land_pow_sub_one0,Nat.pow_mul]
  rwa [hcn_eq]
def checkAllPatsBounds:Bool:=
  allPats.all (fun p=>Nat.blt p.code (Nat.shiftLeft 1 48)&&Nat.blt p.len 32&&Nat.blt p.msc 64)
theorem allPats_bounds_ok:checkAllPatsBounds=true:=by decide +kernel
theorem dfa_prune_contra {e19 sc20:ℕ} {y:List ℕ} {U:List (List ℕ)} {Ps:List (List (List ℕ))}
    (hy:PermW 8 y) (hU:∀ u∈U,PermW 8 u)
    (hinv:DfaInv e19 y U) (hlt:sc20<Nat.shiftRight e19 14)
    (hloc:LocChain 56 y U sc20 2 0 Ps):False:=by
  set q:=Nat.land e19 16383
  have hms_pos:0<dfaMinSc q:=by rw [←hinv.2.1];omega
  have hchk:=dfaMinSc_at hinv.1
  unfold checkOneMinSc at hchk;dsimp only at hchk
  rw [N8Line1Local.cond_rec,beq_false_ne (by omega:dfaMinSc q≠0)] at hchk
  dsimp only [Bool.cond_false] at hchk
  rw [N8Line1Local.cond_rec] at hchk
  cases hpi:Nat.blt (dfaPatIdx q) dfaNPats with
  | false=>rw [hpi] at hchk;cases hchk
  | true =>
    rw [hpi] at hchk;dsimp only [Bool.cond_true] at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨⟨hplen1,hplen_le⟩,hcode_eq⟩,hms_le⟩
    rcases patLut_at (Nat.le_of_ble_eq_true hpi) with ⟨p,hp_mem,hpat_eq,hp_safe⟩
    have hpb:=List.all_eq_true.mp allPats_bounds_ok p hp_mem
    simp only [Bool.and_eq_true] at hpb
    have hp_code_lt:p.code<2^48:=by simpa [shiftLeft_eq_mul0] using Nat.le_of_ble_eq_true hpb.1.1
    have hp_len_lt:p.len<32:=Nat.le_of_ble_eq_true hpb.1.2
    have hp_msc_lt:p.msc<64:=Nat.le_of_ble_eq_true hpb.2
    have hlor1:Nat.lor (Nat.shiftLeft p.len 48) p.code=p.len*2^48+p.code:=by
      apply Nat.eq_of_testBit_eq;intro i
      change ((p.len <<< 48) ||| p.code).testBit i=(p.len*2^48+p.code).testBit i
      rw [Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases hi:i<48
      · have hge:¬ 48<=i:=by omega
        simp only [hge,decide_false,Bool.false_and,Bool.false_or,Nat.testBit_eq_decide_div_mod_eq]
        have hpow:2^48=2^i*(2*2^(48 - i - 1)):=by rw [←Nat.pow_succ',← Nat.pow_add];congr 1;omega
        have hdiv:(p.len*2^48+p.code) / 2^i=2*(p.len*2^(48 - i - 1))+p.code / 2^i:=by
          have hmul:p.len*2^48=2^i*(2*(p.len*2^(48 - i - 1))):=by
            rw [hpow,← Nat.mul_assoc,Nat.mul_comm p.len (2^i),Nat.mul_assoc]
            congr 1;rw [←Nat.mul_assoc,Nat.mul_comm p.len 2,Nat.mul_assoc]
          rw [hmul,Nat.mul_add_div (Nat.pow_pos (by omega))]
        rw [hdiv,Nat.mul_add_mod]
      · have hge:48<=i:=by omega
        have hcf:p.code.testBit i=false:=Nat.testBit_lt_two_pow (lt_of_lt_of_le hp_code_lt (Nat.pow_le_pow_right (by omega) hge))
        simp only [hge,decide_true,Bool.true_and,hcf,Bool.or_false,Nat.testBit_eq_decide_div_mod_eq]
        have hpow:2^i=2^48*2^(i - 48):=by rw [←Nat.pow_add,Nat.add_sub_of_le hge]
        rw [hpow,← Nat.div_div_eq_div_mul,Nat.mul_comm p.len (2^48),
            Nat.mul_add_div (Nat.pow_pos (by omega)),Nat.div_eq_of_lt hp_code_lt,Nat.add_zero]
    have hlow_lt:p.len*2^48+p.code<2^53:=by
      have:p.len<=31:=by omega
      have h53:2^53=32*2^48:=by decide
      omega
    have hlor2:Nat.lor (Nat.shiftLeft p.msc 53) (p.len*2^48+p.code)=p.msc*2^53+(p.len*2^48+p.code):=by
      apply Nat.eq_of_testBit_eq;intro i
      change ((p.msc <<< 53) ||| _).testBit i=(p.msc*2^53+_).testBit i
      rw [Nat.testBit_or,Nat.testBit_shiftLeft]
      by_cases hi:i<53
      · have hge:¬ 53<=i:=by omega
        simp only [hge,decide_false,Bool.false_and,Bool.false_or,Nat.testBit_eq_decide_div_mod_eq]
        have hpow:2^53=2^i*(2*2^(53 - i - 1)):=by rw [←Nat.pow_succ',← Nat.pow_add];congr 1;omega
        have hdiv:(p.msc*2^53+(p.len*2^48+p.code)) / 2^i =
            2*(p.msc*2^(53 - i - 1))+(p.len*2^48+p.code) / 2^i:=by
          have hmul:p.msc*2^53=2^i*(2*(p.msc*2^(53 - i - 1))):=by
            rw [hpow,← Nat.mul_assoc,Nat.mul_comm p.msc (2^i),Nat.mul_assoc]
            congr 1;rw [←Nat.mul_assoc,Nat.mul_comm p.msc 2,Nat.mul_assoc]
          rw [hmul,Nat.mul_add_div (Nat.pow_pos (by omega))]
        rw [hdiv,Nat.mul_add_mod]
      · have hge:53<=i:=by omega
        have hlf:(p.len*2^48+p.code).testBit i=false:=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hlow_lt (Nat.pow_le_pow_right (by omega) hge))
        simp only [hge,decide_true,Bool.true_and,hlf,Bool.or_false,Nat.testBit_eq_decide_div_mod_eq]
        have hpow:2^i=2^53*2^(i - 53):=by rw [←Nat.pow_add,Nat.add_sub_of_le hge]
        rw [hpow,← Nat.div_div_eq_div_mul,Nat.mul_comm p.msc (2^53),
            Nat.mul_add_div (Nat.pow_pos (by omega)),Nat.div_eq_of_lt hlow_lt,Nat.add_zero]
    have hprobe_val:patLutProbe (dfaPatIdx q)=p.msc*2^53+(p.len*2^48+p.code):=by
      rw [hpat_eq,hlor1,hlor2]
    have he_code:Nat.land (patLutProbe (dfaPatIdx q)) 0xffffffffffff=p.code:=by
      rw [hprobe_val,show (0xffffffffffff:ℕ)=2^48 - 1 by decide,land_pow_sub_one0]
      have h53:2^53=32*2^48:=by decide
      rw [h53];omega
    have he_len:Nat.land (Nat.shiftRight (patLutProbe (dfaPatIdx q)) 48) 31=p.len:=by
      rw [hprobe_val,shiftRight_eq_div0,show (31:ℕ)=2^5 - 1 by decide,land_pow_sub_one0]
      have h53:2^53=32*2^48:=by decide
      rw [h53];omega
    have he_msc:Nat.shiftRight (patLutProbe (dfaPatIdx q)) 53=p.msc:=by
      rw [hprobe_val,shiftRight_eq_div0];omega
    rw [he_len] at hplen1 hplen_le hcode_eq
    rw [he_code] at hcode_eq
    rw [he_msc] at hms_le
    have hplen1':1<=p.len:=Nat.le_of_ble_eq_true hplen1
    have hplen_le':p.len<=Nat.shiftRight (dfaWord q) 48:=Nat.le_of_ble_eq_true hplen_le
    have hms_le':dfaMinSc q<=p.msc:=Nat.le_of_ble_eq_true hms_le
    have hp_code_mod:Nat.land (dfaWord q) 0xffffffffffff%8^p.len=p.code:=by
      have hceq:=Nat.eq_of_beq_eq_true hcode_eq
      simp only [Nat.sub_eq,Nat.mul_eq] at hceq
      rw [shiftLeft_eq_mul0,Nat.one_mul,land_pow_sub_one0,Nat.pow_mul] at hceq
      exact hceq
    have hmsuf:MacSuffix p.len p.code y U:=by
      rw [←hp_code_mod]
      exact macSuffix_trunc hinv.2.2 p.len hplen_le'
    rcases buildMacPat_of_macSuffix hy hmsuf with ⟨u0,hu0,hy_pat,hH_pat⟩
    have hseed_y:=macSuffix_last_seed (by omega) hmsuf
    have hseed_r:=seedMatch_relabel hu0 hy hU hseed_y
    have hsc_le:sc20<=p.msc - 1:=by
      have hq_lt:sc20<dfaMinSc q:=by dsimp only [q];rwa [←hinv.2.1]
      omega
    have hloc_r:=locChain_relabel hu0 hy hU (locChain_mono hsc_le (Or.inl rfl) hloc)
    have hUr:∀ u∈U.map (List.map (relab u0)),PermW 8 u:=fun u hu=>by
      rcases List.mem_map.mp hu with ⟨u1,hu1,rfl⟩;exact hu0.map_relab (hU u1 hu1)
    unfold SafeMacPat at hp_safe;dsimp only at hp_safe
    rcases hp_safe with ⟨_,_,hsm⟩
    have hlsym_lt:Nat.land p.code 7<8:=by
      rw [show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];exact Nat.mod_lt _ (by decide)
    have hlz_eq:Nat.add (Nat.shiftRight (Nat.land p.code 7) 1) 1=Nat.land p.code 7 / 2+1:=by
      rw [shiftRight_eq_div0];rfl
    have hld_eq:Nat.add (Nat.land (Nat.land p.code 7) 1) 2=Nat.land p.code 7%2+2:=by
      rw [show (1:ℕ)=2^1 - 1 by decide,land_pow_sub_one0];rfl
    have hidx_eq:Nat.add (Nat.mul 6 (Nat.add (Nat.shiftRight (Nat.land p.code 7) 1) 1))
        (Nat.sub (Nat.add (Nat.land (Nat.land p.code 7) 1) 2) 1) =
        (Nat.land p.code 7 / 2+1)*6+((Nat.land p.code 7%2+2) - 1):=by
      rw [hlz_eq,hld_eq];simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq];omega
    rw [hidx_eq,hy_pat] at hsm
    exact safeMac_contra 28 (by omega) (by omega) (by omega) (by omega)
      (hu0.map_relab hy) hUr hH_pat hseed_r hloc_r hsm
theorem filterLoc7_bit_set {lpSlice sc20 rm d:ℕ} (hd:d<=6)
    (hrm:Nat.land rm (Nat.shiftLeft 1 d)≠0)
    (hthr:Nat.land (Nat.shiftRight lpSlice (7*d)) 127<=sc20) :
    Nat.land (filterLoc7 lpSlice sc20 rm) (Nat.shiftLeft 1 d)≠0:=by
  rw [bit_test_ne_zero]
  unfold filterLoc7;dsimp only
  have hd7:d=0\/d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
  rcases hd7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Nat.land rm 1≠0 at hrm
    apply lor_testBit_left
    rw [N8Line1Local.cond_rec,beq_false_ne hrm];dsimp only [Bool.cond_false]
    rw [N8Line1Local.cond_rec,Nat.ble_eq.mpr (by simpa using hthr)];rfl
  · change Nat.land rm 2≠0 at hrm
    apply lor_testBit_right;apply lor_testBit_left
    rw [N8Line1Local.cond_rec,beq_false_ne hrm];dsimp only [Bool.cond_false]
    rw [N8Line1Local.cond_rec,Nat.ble_eq.mpr (by simpa using hthr)];rfl
  · change Nat.land rm 4≠0 at hrm
    apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_left
    rw [N8Line1Local.cond_rec,beq_false_ne hrm];dsimp only [Bool.cond_false]
    rw [N8Line1Local.cond_rec,Nat.ble_eq.mpr (by simpa using hthr)];rfl
  · change Nat.land rm 8≠0 at hrm
    apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_left
    rw [N8Line1Local.cond_rec,beq_false_ne hrm];dsimp only [Bool.cond_false]
    rw [N8Line1Local.cond_rec,Nat.ble_eq.mpr (by simpa using hthr)];rfl
  · change Nat.land rm 16≠0 at hrm
    apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_left
    rw [N8Line1Local.cond_rec,beq_false_ne hrm];dsimp only [Bool.cond_false]
    rw [N8Line1Local.cond_rec,Nat.ble_eq.mpr (by simpa using hthr)];rfl
  · change Nat.land rm 32≠0 at hrm
    apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_left
    rw [N8Line1Local.cond_rec,beq_false_ne hrm];dsimp only [Bool.cond_false]
    rw [N8Line1Local.cond_rec,Nat.ble_eq.mpr (by simpa using hthr)];rfl
  · change Nat.land rm 64≠0 at hrm
    apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right
    rw [N8Line1Local.cond_rec,beq_false_ne hrm];dsimp only [Bool.cond_false]
    rw [N8Line1Local.cond_rec,Nat.ble_eq.mpr (by simpa using hthr)];rfl
theorem pack6_ek_extract {w0 w1 w2 w3 w4 w5 ek:ℕ}
    (h0:w0<128) (h1:w1<128) (h2:w2<128) (h3:w3<128) (h4:w4<128) (h5:w5<128)
    (hek:ek<6) :
    Nat.land (Nat.shiftRight
      (Nat.lor w0 (Nat.lor (Nat.shiftLeft w1 7) (Nat.lor (Nat.shiftLeft w2 14)
        (Nat.lor (Nat.shiftLeft w3 21) (Nat.lor (Nat.shiftLeft w4 28) (Nat.shiftLeft w5 35))))))
      (Nat.mul 7 ek)) 127 =
      match ek with | 0=>w0 | 1=>w1 | 2=>w2 | 3=>w3 | 4=>w4 | _=>w5:=by
  apply Nat.eq_of_testBit_eq;intro i
  change (((w0 ||| ((w1 <<< 7) ||| ((w2 <<< 14) ||| ((w3 <<< 21) ||| ((w4 <<< 28) ||| (w5 <<< 35)))))) >>> (7*ek)) &&& 127).testBit i=_
  rw [Nat.testBit_and,Nat.testBit_shiftRight]
  have hlt127:∀ w<128,∀ k ≥ 7,w.testBit k=false:=fun w hw k hk =>
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show w<2^7 by omega) (Nat.pow_le_pow_right (by omega) hk))
  by_cases hi:i<7
  · have h127:(127:ℕ).testBit i=true:=by
      have:(127:ℕ)=2^7 - 1:=by decide
      rw [this,Nat.testBit_two_pow_sub_one];exact decide_eq_true hi
    rw [h127,Bool.and_true]
    simp only [Nat.testBit_or,Nat.testBit_shiftLeft]
    have hek6:ek=0\/ek=1\/ek=2\/ek=3\/ek=4\/ek=5:=by omega
    rcases hek6 with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.mul_zero,Nat.zero_add,show ¬ 7<=i by omega,show ¬ 14<=i by omega,
        show ¬ 21<=i by omega,show ¬ 28<=i by omega,show ¬ 35<=i by omega,decide_false,Bool.false_and,Bool.or_false]
    · simp only [Nat.mul_one,show 7<=7+i by omega,show ¬ 14<=7+i by omega,
        show ¬ 21<=7+i by omega,show ¬ 28<=7+i by omega,show ¬ 35<=7+i by omega,
        decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.or_false,
        hlt127 w0 h0 (7+i) (by omega),Bool.false_or,Nat.add_sub_cancel_left]
    · simp only [show 7*2=14 by rfl,show 7<=14+i by omega,show 14<=14+i by omega,
        show ¬ 21<=14+i by omega,show ¬ 28<=14+i by omega,show ¬ 35<=14+i by omega,
        decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.or_false,
        hlt127 w0 h0 (14+i) (by omega),hlt127 w1 h1 (14+i - 7) (by omega),Bool.false_or,Nat.add_sub_cancel_left]
    · simp only [show 7*3=21 by rfl,show 7<=21+i by omega,show 14<=21+i by omega,
        show 21<=21+i by omega,show ¬ 28<=21+i by omega,show ¬ 35<=21+i by omega,
        decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.or_false,
        hlt127 w0 h0 (21+i) (by omega),hlt127 w1 h1 (21+i - 7) (by omega),hlt127 w2 h2 (21+i - 14) (by omega),
        Bool.false_or,Nat.add_sub_cancel_left]
    · simp only [show 7*4=28 by rfl,show 7<=28+i by omega,show 14<=28+i by omega,
        show 21<=28+i by omega,show 28<=28+i by omega,show ¬ 35<=28+i by omega,
        decide_true,decide_false,Bool.true_and,Bool.false_and,Bool.or_false,
        hlt127 w0 h0 (28+i) (by omega),hlt127 w1 h1 (28+i - 7) (by omega),hlt127 w2 h2 (28+i - 14) (by omega),
        hlt127 w3 h3 (28+i - 21) (by omega),Bool.false_or,Nat.add_sub_cancel_left]
    · simp only [show 7*5=35 by rfl,show 7<=35+i by omega,show 14<=35+i by omega,
        show 21<=35+i by omega,show 28<=35+i by omega,show 35<=35+i by omega,
        decide_true,Bool.true_and,
        hlt127 w0 h0 (35+i) (by omega),hlt127 w1 h1 (35+i - 7) (by omega),hlt127 w2 h2 (35+i - 14) (by omega),
        hlt127 w3 h3 (35+i - 21) (by omega),hlt127 w4 h4 (35+i - 28) (by omega),Bool.false_or,Nat.add_sub_cancel_left]
  · have h127:(127:ℕ).testBit i=false:=hlt127 127 (by omega) i (by omega)
    rw [h127,Bool.and_false]
    have hek6:ek=0\/ek=1\/ek=2\/ek=3\/ek=4\/ek=5:=by omega
    rcases hek6 with rfl | rfl | rfl | rfl | rfl | rfl<;>exact (hlt127 _ (by assumption) i (by omega)).symm
theorem filterLoc7_lt_128 (lp sc rm:ℕ):filterLoc7 lp sc rm<128:=by
  unfold filterLoc7
  have h1:∀ a b,a<128->b<128->Nat.lor a b<128:=fun a b ha hb =>
    Nat.or_lt_two_pow (n:=7) ha hb
  have hsel:∀ c v,v<128->sel(c,v,0)<128:=fun c v hv=>by
    rw [N8Line1Local.cond_rec];cases c<;>simp only [Bool.cond_true,Bool.cond_false]<;>omega
  have hsel0:∀ c v,v<128->sel(c,0,v)<128:=fun c v hv=>by
    rw [N8Line1Local.cond_rec];cases c<;>simp only [Bool.cond_true,Bool.cond_false]<;>omega
  repeat (first | apply h1 | (apply hsel0;apply hsel;omega))
theorem fwdRuleMask_bit_set {sc20 f p01 zrun started d:ℕ}
    (hst_le:started<=1) (hp01_le:p01<=1) (hd:d<=6)
    (h0:d=0->started=1/\p01=0/\f≠1/\zrun<5)
    (hpos:0<d →
      (started=0->(if d=1 then 36 else if d=2 then 31 else if d=3 then 40 else if d=4 then 49 else if d=5 then 54 else 63)<=sc20+4) ∧
      (started=1 →
        (p01=1->2<=d) ∧
        (p01=0->f=0->(if 2<=zrun then 29 else 27)<=sc20/\(d=1->36<=sc20+4)) ∧
        (if d=1 then 22 else if d=2 then 31 else if d=3 then 40 else if d=4 then 49 else if d=5 then 54 else 63)<=sc20+4)) :
    Nat.land (fwdRuleMask sc20 f p01 zrun started) (Nat.shiftLeft 1 d)≠0:=by
  rw [bit_test_ne_zero]
  unfold fwdRuleMask;dsimp only
  have hbit_sel:∀ (c:Bool) (k:ℕ),c=true->(sel(c,2^k,0)).testBit k=true:=fun c k hc=>by
    rw [N8Line1Local.cond_rec,hc];dsimp only [Bool.cond_true]
    rw [Nat.testBit_two_pow_self]
  rw [N8Line1Local.cond_rec]
  by_cases hst:started=0
  · rw [hst,Nat.beq_refl];dsimp only [Bool.cond_true]
    have hdpos:0<d:=by by_contra h;have:=(h0 (by omega)).1;omega
    have hbd:=(hpos hdpos).1 hst
    have hd6:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
    rcases hd6 with rfl | rfl | rfl | rfl | rfl | rfl
    · apply lor_testBit_left;exact hbit_sel _ 1 (Nat.ble_eq.mpr hbd)
    · apply lor_testBit_right;apply lor_testBit_left;exact hbit_sel _ 2 (Nat.ble_eq.mpr hbd)
    · apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_left;exact hbit_sel _ 3 (Nat.ble_eq.mpr hbd)
    · apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_left;exact hbit_sel _ 4 (Nat.ble_eq.mpr hbd)
    · apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_left;exact hbit_sel _ 5 (Nat.ble_eq.mpr hbd)
    · apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;exact hbit_sel _ 6 (Nat.ble_eq.mpr hbd)
  · have hst1:started=1:=by omega
    rw [beq_false_ne hst];dsimp only [Bool.cond_false];rw [N8Line1Local.cond_rec]
    by_cases hp1:p01=1
    · rw [hp1,Nat.beq_refl];dsimp only [Bool.cond_true]
      have hdpos:0<d:=by by_contra h;have:=(h0 (by omega)).2.1;omega
      have h2:=(hpos hdpos).2 hst1
      have hd2:2<=d:=h2.1 hp1
      have hbd:=h2.2.2
      have hd5:d=2\/d=3\/d=4\/d=5\/d=6:=by omega
      rcases hd5 with rfl | rfl | rfl | rfl | rfl
      · apply lor_testBit_left;exact hbit_sel _ 2 (Nat.ble_eq.mpr hbd)
      · apply lor_testBit_right;apply lor_testBit_left;exact hbit_sel _ 3 (Nat.ble_eq.mpr hbd)
      · apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_left;exact hbit_sel _ 4 (Nat.ble_eq.mpr hbd)
      · apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_left;exact hbit_sel _ 5 (Nat.ble_eq.mpr hbd)
      · apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;exact hbit_sel _ 6 (Nat.ble_eq.mpr hbd)
    · have hp0:p01=0:=by omega
      rw [beq_false_ne hp1];dsimp only [Bool.cond_false];rw [N8Line1Local.cond_rec]
      by_cases hd0:d=0
      · subst hd0
        rcases h0 rfl with ⟨_,_,hf1,hz5⟩
        have hm0:sel(Nat.beq f 1,0,sel(Nat.blt zrun 5,1,0))=1:=by
          rw [N8Line1Local.cond_rec,beq_false_ne hf1];dsimp only [Bool.cond_false]
          rw [N8Line1Local.cond_rec,blt_eq_true_of_lt hz5];rfl
        rw [hm0]
        cases sel(Nat.beq f 0,Nat.ble (sel(Nat.ble 2 zrun,29,27)) sc20,true)
        · dsimp only [Bool.cond_false];decide
        · dsimp only [Bool.cond_true];apply lor_testBit_left;decide
      · have hdpos:0<d:=by omega
        have h2:=(hpos hdpos).2 hst1
        have hokPos:sel(Nat.beq f 0,Nat.ble (sel(Nat.ble 2 zrun,29,27)) sc20,true)=true:=by
          rw [N8Line1Local.cond_rec]
          by_cases hf0:f=0
          · rw [hf0,Nat.beq_refl];dsimp only [Bool.cond_true]
            have hz:=(h2.2.1 hp0 hf0).1
            rw [N8Line1Local.cond_rec]
            by_cases h2z:2<=zrun
            · rw [Nat.ble_eq.mpr h2z];dsimp only [Bool.cond_true];exact Nat.ble_eq.mpr (by simpa [h2z] using hz)
            · rw [ble_eq_false_of_lt (show zrun<2 by omega)];dsimp only [Bool.cond_false];exact Nat.ble_eq.mpr (by simpa [h2z] using hz)
          · rw [beq_false_ne hf0];rfl
        rw [hokPos];dsimp only [Bool.cond_true]
        apply lor_testBit_right
        have hbd:=h2.2.2
        have hd6:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
        rcases hd6 with rfl | rfl | rfl | rfl | rfl | rfl
        · apply lor_testBit_left
          have hc1:(Nat.ble 22 (Nat.add sc20 4)&&sel(Nat.beq f 0,Nat.ble 36 (Nat.add sc20 4),true))=true:=by
            rw [Bool.and_eq_true,Nat.ble_eq.mpr (by simpa [Nat.add_eq] using hbd),N8Line1Local.cond_rec]
            refine ⟨rfl,?_⟩
            by_cases hf0:f=0
            · rw [hf0,Nat.beq_refl];dsimp only [Bool.cond_true];exact Nat.ble_eq.mpr (by simpa [Nat.add_eq] using (h2.2.1 hp0 hf0).2 rfl)
            · rw [beq_false_ne hf0];rfl
          exact hbit_sel _ 1 hc1
        · apply lor_testBit_right;apply lor_testBit_left;exact hbit_sel _ 2 (Nat.ble_eq.mpr hbd)
        · apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_left;exact hbit_sel _ 3 (Nat.ble_eq.mpr hbd)
        · apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_left;exact hbit_sel _ 4 (Nat.ble_eq.mpr hbd)
        · apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_left;exact hbit_sel _ 5 (Nat.ble_eq.mpr hbd)
        · apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;exact hbit_sel _ 6 (Nat.ble_eq.mpr hbd)
theorem bwRuleMask_bit_set {sc20 f zrun started d:ℕ}
    (hst_le:started<=1) (hd:d<=6)
    (h0:d=0->f≠1/\zrun<5)
    (hpos:0<d →
      (f=0->started=1->(if zrun=5 then 38 else if zrun=4 then 34 else 32)<=sc20/\(d=1->41<=sc20+4)) ∧
      (if d=1 then 27 else if d=2 then 36 else if d=3 then 45 else if d=4 then 54 else if d=5 then 63 else 72)<=sc20+4) :
    Nat.land (bwRuleMask sc20 f zrun started) (Nat.shiftLeft 1 d)≠0:=by
  rw [bit_test_ne_zero]
  unfold bwRuleMask;dsimp only
  have hbit_sel:∀ (c:Bool) (k:ℕ),c=true->(sel(c,2^k,0)).testBit k=true:=fun c k hc=>by
    rw [N8Line1Local.cond_rec,hc];dsimp only [Bool.cond_true]
    rw [Nat.testBit_two_pow_self]
  rw [N8Line1Local.cond_rec]
  by_cases hd0:d=0
  · subst hd0
    rcases h0 rfl with ⟨hf1,hz5⟩
    have hm0:sel(Nat.beq f 1,0,sel(Nat.blt zrun 5,1,0))=1:=by
      rw [N8Line1Local.cond_rec,beq_false_ne hf1];dsimp only [Bool.cond_false]
      rw [N8Line1Local.cond_rec,blt_eq_true_of_lt hz5];rfl
    rw [hm0]
    cases sel(Nat.beq f 0&&Nat.beq started 1,Nat.ble (sel(Nat.beq zrun 5,38,sel(Nat.beq zrun 4,34,32))) sc20,true)
    · dsimp only [Bool.cond_false];decide
    · dsimp only [Bool.cond_true];apply lor_testBit_left;decide
  · have hdpos:0<d:=by omega
    rcases hpos hdpos with ⟨hf0_c,hbd⟩
    have hokPos:sel(Nat.beq f 0&&Nat.beq started 1,Nat.ble (sel(Nat.beq zrun 5,38,sel(Nat.beq zrun 4,34,32))) sc20,true)=true:=by
      rw [N8Line1Local.cond_rec]
      cases hfs:(Nat.beq f 0&&Nat.beq started 1) with
      | false=>rfl
      | true =>
        simp only [Bool.and_eq_true] at hfs
        have hz:=(hf0_c (Nat.eq_of_beq_eq_true hfs.1) (Nat.eq_of_beq_eq_true hfs.2)).1
        rw [N8Line1Local.cond_rec]
        by_cases hz5:zrun=5
        · rw [hz5,Nat.beq_refl];dsimp only [Bool.cond_true];exact Nat.ble_eq.mpr (by simpa [hz5] using hz)
        · rw [beq_false_ne hz5];dsimp only [Bool.cond_false];rw [N8Line1Local.cond_rec]
          by_cases hz4:zrun=4
          · rw [hz4,Nat.beq_refl];dsimp only [Bool.cond_true];exact Nat.ble_eq.mpr (by simpa [hz5,hz4] using hz)
          · rw [beq_false_ne hz4];dsimp only [Bool.cond_false];exact Nat.ble_eq.mpr (by simpa [hz5,hz4] using hz)
    rw [hokPos];dsimp only [Bool.cond_true]
    apply lor_testBit_right
    have hd6:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
    rcases hd6 with rfl | rfl | rfl | rfl | rfl | rfl
    · apply lor_testBit_left
      have hc1:(Nat.ble 27 (Nat.add sc20 4)&&sel(Nat.beq f 0&&Nat.beq started 1,Nat.ble 41 (Nat.add sc20 4),true))=true:=by
        rw [Bool.and_eq_true,Nat.ble_eq.mpr (by simpa [Nat.add_eq] using hbd),N8Line1Local.cond_rec]
        refine ⟨rfl,?_⟩
        cases hfs:(Nat.beq f 0&&Nat.beq started 1) with
        | false=>rfl
        | true =>
          simp only [Bool.and_eq_true] at hfs
          exact Nat.ble_eq.mpr (by simpa [Nat.add_eq] using (hf0_c (Nat.eq_of_beq_eq_true hfs.1) (Nat.eq_of_beq_eq_true hfs.2)).2 rfl)
      exact hbit_sel _ 1 hc1
    · apply lor_testBit_right;apply lor_testBit_left;exact hbit_sel _ 2 (Nat.ble_eq.mpr hbd)
    · apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_left;exact hbit_sel _ 3 (Nat.ble_eq.mpr hbd)
    · apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_left;exact hbit_sel _ 4 (Nat.ble_eq.mpr hbd)
    · apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_left;exact hbit_sel _ 5 (Nat.ble_eq.mpr hbd)
    · apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;apply lor_testBit_right;exact hbit_sel _ 6 (Nat.ble_eq.mpr hbd)
theorem mul_rep6_ek_extract {rm ek:ℕ} (hrm:rm<128) (hek:ek<6) :
    Nat.land (Nat.shiftRight (Nat.mul rm 0x810204081) (Nat.mul 7 ek)) 127=rm:=by
  have hall:∀ r<128,∀ e<6,Nat.land (Nat.shiftRight (Nat.mul r 0x810204081) (Nat.mul 7 e)) 127=r:=by decide
  exact hall rm hrm ek hek
theorem expectedSmFwd_bit_set {pz pd sc20 f p01 zrun ek d:ℕ}
    (hpz:pz<=4) (hpd1:1<=pd) (hpd6:pd<=6) (hz4:zrun<=4)
    (hf_rel:(zrun=0->(f=2/\p01=0)\/(f=1/\p01<=1))/\(1<=zrun->f=0/\p01=0))
    (hek:ek<6) (hd:d<=6) (hz_ek:d=0->1<=zrun->ek=5)
    (hrm:Nat.land (fwdRuleMask sc20 f p01 zrun 1) (Nat.shiftLeft 1 d)≠0)
    (hthr:Nat.land (Nat.shiftRight (locMinPack (pz*30+(pd - 1)*5+zrun)) (7*(7*ek+d))) 127<=sc20) :
    let idx:=pz*6+(pd - 1)
    let fc:=sel(Nat.beq zrun 0,sel(Nat.beq f 2,2,p01),Nat.add zrun 2)
    Nat.land (Nat.land (Nat.shiftRight (expectedSmFwd idx fc sc20) (Nat.mul 7 ek)) 127) (Nat.shiftLeft 1 d)≠0:=by
  intro idx fc
  have hfc_z:sel(Nat.blt fc 3,0,Nat.sub fc 2)=zrun:=by
    dsimp only [fc];rw [N8Line1Local.cond_rec]
    by_cases hz0:zrun=0
    · rw [hz0,Nat.beq_refl];dsimp only [Bool.cond_true]
      rcases hf_rel.1 hz0 with ⟨rfl,rfl⟩ | ⟨rfl,hp1⟩
      · rfl
      · have hp:p01=0\/p01=1:=by omega
        rcases hp with rfl | rfl<;>rfl
    · rw [beq_false_ne hz0];dsimp only [Bool.cond_false]
      rw [blt_eq_false_of_le (by simp only [Nat.add_eq];omega)];dsimp only [Bool.cond_false]
      simp only [Nat.add_eq,Nat.sub_eq];omega
  have hfc_f:sel(Nat.beq fc 2,2,sel(Nat.blt fc 2,1,0))=f:=by
    dsimp only [fc];rw [N8Line1Local.cond_rec]
    by_cases hz0:zrun=0
    · rw [hz0,Nat.beq_refl];dsimp only [Bool.cond_true]
      rcases hf_rel.1 hz0 with ⟨rfl,rfl⟩ | ⟨rfl,hp1⟩
      · rfl
      · have hp:p01=0\/p01=1:=by omega
        rcases hp with rfl | rfl<;>rfl
    · rw [beq_false_ne hz0];dsimp only [Bool.cond_false]
      rw [(hf_rel.2 (by omega)).1]
      rw [beq_false_ne (by simp only [Nat.add_eq];omega:Nat.add zrun 2≠2)];dsimp only [Bool.cond_false]
      rw [blt_eq_false_of_le (by simp only [Nat.add_eq];omega)]
  have hfc_p01:sel(Nat.beq fc 1,1,0)=p01:=by
    dsimp only [fc];rw [N8Line1Local.cond_rec]
    by_cases hz0:zrun=0
    · rw [hz0,Nat.beq_refl];dsimp only [Bool.cond_true]
      rcases hf_rel.1 hz0 with ⟨rfl,rfl⟩ | ⟨rfl,hp1⟩
      · rfl
      · have hp:p01=0\/p01=1:=by omega
        rcases hp with rfl | rfl<;>rfl
    · rw [beq_false_ne hz0];dsimp only [Bool.cond_false]
      rw [(hf_rel.2 (by omega)).2]
      rw [beq_false_ne (by simp only [Nat.add_eq];omega:Nat.add zrun 2≠1)];rfl
  unfold expectedSmFwd;dsimp only
  rw [hfc_z,hfc_f,hfc_p01]
  rw [pack6_ek_extract (filterLoc7_lt_128 _ _ _) (filterLoc7_lt_128 _ _ _) (filterLoc7_lt_128 _ _ _)
      (filterLoc7_lt_128 _ _ _) (filterLoc7_lt_128 _ _ _) (filterLoc7_lt_128 _ _ _) hek]
  have hkey:Nat.add (Nat.mul 5 idx) zrun=pz*30+(pd - 1)*5+zrun:=by dsimp only [idx];simp only [Nat.add_eq,Nat.mul_eq];omega
  rw [hkey]
  have hrm04:ek<5->Nat.land (sel(Nat.ble 1 zrun,Nat.land (fwdRuleMask sc20 f p01 zrun 1) 126,fwdRuleMask sc20 f p01 zrun 1))
      (Nat.shiftLeft 1 d)≠0:=by
    intro hek5;rw [N8Line1Local.cond_rec]
    by_cases hz1:1<=zrun
    · rw [Nat.ble_eq.mpr hz1];dsimp only [Bool.cond_true]
      have hdpos:d≠0:=fun hd0=>by have:=hz_ek hd0 hz1;omega
      rw [bit_test_ne_zero] at hrm ⊢
      change (_ &&& 126).testBit d=true
      rw [Nat.testBit_and,hrm,Bool.true_and]
      have hd6:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
      rcases hd6 with rfl | rfl | rfl | rfl | rfl | rfl<;>decide
    · rw [ble_eq_false_of_lt (by omega)];exact hrm
  have hshr_add:∀ a b,Nat.shiftRight (Nat.shiftRight (locMinPack (pz*30+(pd - 1)*5+zrun)) a) b =
      Nat.shiftRight (locMinPack (pz*30+(pd - 1)*5+zrun)) (a+b):=fun a b=>by
    rw [shiftRight_eq_div0,shiftRight_eq_div0,shiftRight_eq_div0,Nat.div_div_eq_div_mul,← Nat.pow_add]
  have hek6:ek=0\/ek=1\/ek=2\/ek=3\/ek=4\/ek=5:=by omega
  rcases hek6 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact filterLoc7_bit_set hd (hrm04 (by omega)) (by simpa using hthr)
  · exact filterLoc7_bit_set hd (hrm04 (by omega)) (by rw [hshr_add];simpa [show 49+7*d=7*(7*1+d) by omega] using hthr)
  · exact filterLoc7_bit_set hd (hrm04 (by omega)) (by rw [hshr_add];simpa [show 98+7*d=7*(7*2+d) by omega] using hthr)
  · exact filterLoc7_bit_set hd (hrm04 (by omega)) (by rw [hshr_add];simpa [show 147+7*d=7*(7*3+d) by omega] using hthr)
  · exact filterLoc7_bit_set hd (hrm04 (by omega)) (by rw [hshr_add];simpa [show 196+7*d=7*(7*4+d) by omega] using hthr)
  · exact filterLoc7_bit_set hd hrm (by rw [hshr_add];simpa [show 245+7*d=7*(7*5+d) by omega] using hthr)
theorem expectedSmBw_bit_set {pz pd sc20 f zrun ek d:ℕ}
    (hpz:pz<=4) (hpd1:1<=pd) (hpd6:pd<=6) (hz4:zrun<=4)
    (hf_rel:(zrun=0->f=1\/f=2)/\(1<=zrun->f=0))
    (hek:ek<6) (hd:d<=6) (hz_ek:d=0->1<=zrun->ek=5)
    (hrm:Nat.land (bwRuleMask sc20 f zrun 1) (Nat.shiftLeft 1 d)≠0)
    (hthr:Nat.land (Nat.shiftRight (locMinPack (pz*30+(pd - 1)*5+zrun)) (7*(7*ek+d))) 127<=sc20 - 3) :
    let idx:=pz*6+(pd - 1)
    let fc:=sel(Nat.beq zrun 0,sel(Nat.beq f 2,1,0),Nat.add zrun 1)
    Nat.land (Nat.land (Nat.shiftRight (expectedSmBw idx fc sc20) (Nat.mul 7 ek)) 127) (Nat.shiftLeft 1 d)≠0:=by
  intro idx fc
  have hfc_z:sel(Nat.blt fc 2,0,Nat.sub fc 1)=zrun:=by
    dsimp only [fc];rw [N8Line1Local.cond_rec]
    by_cases hz0:zrun=0
    · rw [hz0,Nat.beq_refl];dsimp only [Bool.cond_true]
      rcases hf_rel.1 hz0 with rfl | rfl<;>rfl
    · rw [beq_false_ne hz0];dsimp only [Bool.cond_false]
      rw [blt_eq_false_of_le (by simp only [Nat.add_eq];omega)];dsimp only [Bool.cond_false]
      simp only [Nat.add_eq,Nat.sub_eq];omega
  have hfc_f:sel(Nat.beq fc 1,2,sel(Nat.beq fc 0,1,0))=f:=by
    dsimp only [fc];rw [N8Line1Local.cond_rec]
    by_cases hz0:zrun=0
    · rw [hz0,Nat.beq_refl];dsimp only [Bool.cond_true]
      rcases hf_rel.1 hz0 with rfl | rfl<;>rfl
    · rw [beq_false_ne hz0];dsimp only [Bool.cond_false]
      rw [hf_rel.2 (by omega)]
      rw [beq_false_ne (by simp only [Nat.add_eq];omega:Nat.add zrun 1≠1)];dsimp only [Bool.cond_false]
      rw [beq_false_ne (by simp only [Nat.add_eq];omega:Nat.add zrun 1≠0)]
  unfold expectedSmBw;dsimp only
  rw [hfc_z,hfc_f]
  rw [pack6_ek_extract (filterLoc7_lt_128 _ _ _) (filterLoc7_lt_128 _ _ _) (filterLoc7_lt_128 _ _ _)
      (filterLoc7_lt_128 _ _ _) (filterLoc7_lt_128 _ _ _) (filterLoc7_lt_128 _ _ _) hek]
  have hkey:Nat.add (Nat.mul 5 idx) zrun=pz*30+(pd - 1)*5+zrun:=by dsimp only [idx];simp only [Nat.add_eq,Nat.mul_eq];omega
  rw [hkey]
  have hrm04:ek<5->Nat.land (sel(Nat.ble 1 zrun,Nat.land (bwRuleMask sc20 f zrun 1) 126,bwRuleMask sc20 f zrun 1))
      (Nat.shiftLeft 1 d)≠0:=by
    intro hek5;rw [N8Line1Local.cond_rec]
    by_cases hz1:1<=zrun
    · rw [Nat.ble_eq.mpr hz1];dsimp only [Bool.cond_true]
      have hdpos:d≠0:=fun hd0=>by have:=hz_ek hd0 hz1;omega
      rw [bit_test_ne_zero] at hrm ⊢
      change (_ &&& 126).testBit d=true
      rw [Nat.testBit_and,hrm,Bool.true_and]
      have hd6:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
      rcases hd6 with rfl | rfl | rfl | rfl | rfl | rfl<;>decide
    · rw [ble_eq_false_of_lt (by omega)];exact hrm
  have hshr_add:∀ a b,Nat.shiftRight (Nat.shiftRight (locMinPack (pz*30+(pd - 1)*5+zrun)) a) b =
      Nat.shiftRight (locMinPack (pz*30+(pd - 1)*5+zrun)) (a+b):=fun a b=>by
    rw [shiftRight_eq_div0,shiftRight_eq_div0,shiftRight_eq_div0,Nat.div_div_eq_div_mul,← Nat.pow_add]
  have hek6:ek=0\/ek=1\/ek=2\/ek=3\/ek=4\/ek=5:=by omega
  rcases hek6 with rfl | rfl | rfl | rfl | rfl | rfl
  · exact filterLoc7_bit_set hd (hrm04 (by omega)) (by simpa using hthr)
  · exact filterLoc7_bit_set hd (hrm04 (by omega)) (by rw [hshr_add];simpa [show 49+7*d=7*(7*1+d) by omega] using hthr)
  · exact filterLoc7_bit_set hd (hrm04 (by omega)) (by rw [hshr_add];simpa [show 98+7*d=7*(7*2+d) by omega] using hthr)
  · exact filterLoc7_bit_set hd (hrm04 (by omega)) (by rw [hshr_add];simpa [show 147+7*d=7*(7*3+d) by omega] using hthr)
  · exact filterLoc7_bit_set hd (hrm04 (by omega)) (by rw [hshr_add];simpa [show 196+7*d=7*(7*4+d) by omega] using hthr)
  · exact filterLoc7_bit_set hd hrm (by rw [hshr_add];simpa [show 245+7*d=7*(7*5+d) by omega] using hthr)
theorem fastZ1Max_props {idx sc20 z:ℕ}
    (hidx:idx<30) (h8:8<=sc20) (hlt:sc20<fastZ1Max idx) (hz1:1<=z) (hz4:z<=4) :
    let zsc:=sc20+4*z
    zsc<=66 ∧
    let mz:=expectedSmFwd idx (2+z) zsc
    Nat.land mz 0x7ffffffff=0 ∧
    Nat.land (Nat.land (Nat.shiftRight mz 35) 127) 114=0 ∧
    (z=4->Nat.land (Nat.land (Nat.shiftRight mz 35) 127) 1=0):=by
  have he:=fastZ1Max_entry_ok hidx
  unfold checkFastZ1MaxEntry at he;dsimp only at he
  simp only [Bool.and_eq_true] at he
  have hsc_e:=nat_rec_range (Nat.sub (fastZ1Max idx) 8) 0 (sc20 - 8) he.2 (by omega) (by simp only [Nat.sub_eq];omega)
  simp only [Bool.and_eq_true] at hsc_e
  have hcz:(let zsc:=Nat.add (Nat.add (sc20 - 8) 8) (Nat.shiftLeft z 2)
      Nat.ble zsc 66 &&
      let mz:=smProbe (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 7 idx) (Nat.add 2 z)) 6) (Nat.sub zsc 8))
      let w5:=Nat.land (Nat.shiftRight mz 35) 127
      Nat.beq (Nat.land mz 0x7ffffffff) 0&&Nat.beq (Nat.land w5 114) 0 &&
        sel(Nat.beq z 4,Nat.beq (Nat.land w5 1) 0,true))=true:=by
    have hz':z=1\/z=2\/z=3\/z=4:=by omega
    rcases hz' with rfl | rfl | rfl | rfl
    · simpa only [Bool.and_eq_true] using hsc_e.1.1.1
    · simpa only [Bool.and_eq_true] using hsc_e.1.1.2
    · simpa only [Bool.and_eq_true] using hsc_e.1.2
    · simpa only [Bool.and_eq_true] using hsc_e.2
  simp only [Bool.and_eq_true] at hcz
  have hzsc_eq:Nat.add (Nat.add (sc20 - 8) 8) (Nat.shiftLeft z 2)=sc20+4*z:=by
    rw [shiftLeft_eq_mul0];simp only [Nat.add_eq];omega
  have h2z_eq:Nat.add 2 z=2+z:=rfl
  rw [hzsc_eq,h2z_eq] at hcz
  have h66:sc20+4*z<=66:=Nat.le_of_ble_eq_true hcz.1
  rw [smProbe_eq hidx (by omega) (by omega) h66] at hcz
  refine ⟨h66,Nat.eq_of_beq_eq_true hcz.2.1.1,Nat.eq_of_beq_eq_true hcz.2.1.2,?_⟩
  intro hz4eq;subst hz4eq;exact Nat.eq_of_beq_eq_true hcz.2.2
theorem hybZ1_decompose {pz pd sc20:ℕ} {y:List ℕ} {U:List (List ℕ)} {P0:List (List ℕ)} {rest0:List (List (List ℕ))}
    (hpz:pz<=4) (hpd1:1<=pd) (hpd6:pd<=6)
    (h8:8<=sc20) (hlt:sc20<fastZ1Max (pz*6+(pd - 1)))
    (hy:PermW 8 y) (hU:∀ u∈U,PermW 8 u)
    (hseed:SeedMatch pz pd 0 y U)
    (hP0:P0=pieceWords (seam5W y) 7)
    (hloc:LocChain 56 y U sc20 2 0 (P0::rest0)) :
    ∃ z,∃ d,∃ rest:List (List (List ℕ)),1 ≤ z/\z ≤ 4/\(d=2\/d=3) ∧
      (∀ w∈macroWords y z d,∀ u∈U,¬ u ~r w) ∧
      List.Pairwise (fun a b=>¬ a ~r b) (macroWords y z d) ∧
      Nat.land (Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft (pz*6+(pd - 1)) 6) sc20) 3)) 255)
        (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))≠0 ∧
      P0::rest0=macroPieces y z d++rest ∧
      LocChain 56 (stepZ_D_W z d y) (U++macroWords y z d) (sc20+4*z+4 - 9*d) 2 0 rest:=by
  set idx:=pz*6+(pd - 1)
  have hidx:idx<30:=by omega
  have hfz32:fastZ1Max idx<=32:=fastZ1Max_le_32 hidx
  have hfz_ok:∀ z,1 ≤ z->z ≤ 4 →
      let zsc:=sc20+4*z
      zsc<=66 ∧
      let mz:=expectedSmFwd idx (2+z) zsc
      Nat.land mz 0x7ffffffff=0 ∧
      Nat.land (Nat.land (Nat.shiftRight mz 35) 127) 114=0 ∧
      (z=4->Nat.land (Nat.land (Nat.shiftRight mz 35) 127) 1=0):=
    fun z hz1 hz4=>fastZ1Max_props hidx h8 hlt hz1 hz4
  have ht0_0:Nat.land (Nat.shiftRight (fastPack idx) (7+21*0)) 127<=sc20+4*0:=by
    have ht:=locMinPack_of_loc56 hpz hpd1 hpd6 (by omega:0<=4) (by omega:5<6) (by omega:0<=6)
      ⟨fun _=>Or.inr rfl,fun h=>by omega⟩ hy hU hseed hloc hP0 (by omega)
    have ⟨ht0_eq,_,_,_⟩:=fastPack_props hpz hpd1 hpd6 (by omega:0<=4)
    rw [ht0_eq];simpa using ht
  cases hloc with
  | @stepPos _ _ _ _ _ _ d0 _ _ _ hd0pos _ hP0' =>
    have hlen:=congrArg List.length (hP0'.symm.trans hP0)
    simp [pieceWords] at hlen;omega
  | @step0 _ _ _ _ _ ek0 _ _ hek0 hP0' hnew0 hpw0 _ _ _ hloc1 =>
    have hek0_eq:ek0=5:=by
      have hhd:seam8W y ek0=seam8W y 5:=by
        have h1:=congrArg (fun l=>l.headD []) (hP0'.symm.trans hP0)
        change (pieceWords (seam8W y ek0) 7).headD []=(pieceWords (seam8W y 5) 7).headD [] at h1
        have hpw_hd:∀ p,(pieceWords p 7).headD []=p:=fun _=>rfl
        rwa [hpw_hd,hpw_hd] at h1
      exact seam8W_inj hy hek0 (by omega) hhd
    subst hek0_eq
    have hzc1:zeroChainWords y 1=P0:=by unfold zeroChainWords;simp [hP0,stepZPowW]
    have hzp1:zeroChainPieces y 1=[P0]:=by unfold zeroChainPieces;simp [hP0,stepZPowW]
    have hstep1_0:stepZPowW 1 y=stepZ1W y:=rfl
    have hseed1:SeedMatch pz pd 1 (stepZPowW 1 y) (U++zeroChainWords y 1):=by
      rw [hzc1,hP0,hstep1_0]
      exact seedMatch_stepZ hy hU hseed (by rwa [←hP0]) (by rwa [←hP0])
    have hdesc:∀ (k:ℕ) (z:ℕ) (restZ:List (List (List ℕ))),
        1<=z->z<=4->z+k=5 →
        (∀ j<z,Nat.land (Nat.shiftRight (fastPack idx) (7+21*j)) 127 ≤ sc20+4*j) →
        (∀ w∈zeroChainWords y z,∀ u∈U,¬ u ~r w) →
        List.Pairwise (fun a b=>¬ a ~r b) (zeroChainWords y z) →
        SeedMatch pz pd z (stepZPowW z y) (U++zeroChainWords y z) →
        LocChain 56 (stepZPowW z y) (U++zeroChainWords y z) (sc20+4*z) 0 z restZ →
        ∃ z',∃ d,∃ rest:List (List (List ℕ)),1 ≤ z'/\z' ≤ 4/\(d=2\/d=3) ∧
          (∀ w∈macroWords y z' d,∀ u∈U,¬ u ~r w) ∧
          List.Pairwise (fun a b=>¬ a ~r b) (macroWords y z' d) ∧
          Nat.land (expectedFsFwd8 idx sc20) (Nat.shiftLeft 1 (if d=2 then z' - 1 else z'+3))≠0 ∧
          zeroChainPieces y z++restZ=macroPieces y z' d++rest ∧
          LocChain 56 (stepZ_D_W z' d y) (U++macroWords y z' d) (sc20+4*z'+4 - 9*d) 2 0 rest:=by
      intro k;induction k with
      | zero=>intro z _ _ hz4 hzk;omega
      | succ k ih =>
        intro z restZ hz1 hz4 hzk ht0 hnewZ hpwZ hseedZ hlocZ
        have hyz:=permW_stepZPowW hy z
        have hUz:∀ u∈U++zeroChainWords y z,PermW 8 u:=by
          intro u hu;rcases List.mem_append.mp hu with h | h
          · exact hU u h
          · rcases List.mem_flatten.mp h with ⟨L,hL,huL⟩
            rcases List.mem_map.mp hL with ⟨j,_,rfl⟩
            rcases List.mem_map.mp huL with ⟨s,hs,rfl⟩
            exact permW_pieceBlkW (permW_seam5W (permW_stepZPowW hy j)) (List.mem_range.mp hs)
        have ⟨_,hlo0,hw5_114,hw5_z4⟩:=hfz_ok z hz1 hz4
        have hfc_eq:sel(Nat.beq z 0,sel(Nat.beq 0 2,2,0),Nat.add z 2)=2+z:=by
          rw [N8Line1Local.cond_rec,beq_false_ne (by omega:z≠0)];dsimp only [Bool.cond_false]
          simp only [Nat.add_eq];omega
        have h_ek_must5:∀ ek<6,∀ d ≤ 6,
            Nat.land (Nat.land (Nat.shiftRight (expectedSmFwd idx (2+z) (sc20+4*z)) (Nat.mul 7 ek)) 127)
              (Nat.shiftLeft 1 d)≠0->ek=5:=by
          intro ek hek d _ hsm_bit
          by_contra hne
          have hzero:Nat.land (Nat.shiftRight (expectedSmFwd idx (2+z) (sc20+4*z)) (Nat.mul 7 ek)) 127=0:=by
            apply Nat.eq_of_testBit_eq;intro i;rw [Nat.zero_testBit]
            change ((_ >>> (7*ek)) &&& 127).testBit i=false
            rw [Nat.testBit_and,Nat.testBit_shiftRight]
            by_cases hi:i<7
            · have h0':=congrArg (fun n=>n.testBit (7*ek+i)) hlo0
              rw [Nat.zero_testBit] at h0'
              change (_ &&& 0x7ffffffff).testBit (7*ek+i)=false at h0'
              rw [Nat.testBit_and] at h0'
              have hm:(0x7ffffffff:ℕ).testBit (7*ek+i)=true:=by
                have:(0x7ffffffff:ℕ)=2^35 - 1:=by decide
                rw [this,Nat.testBit_two_pow_sub_one];exact decide_eq_true (by omega)
              rw [hm,Bool.and_true] at h0';rw [h0',Bool.false_and]
            · have:(127:ℕ).testBit i=false:=
                Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide:127<2^7) (Nat.pow_le_pow_right (by omega) (by omega)))
              rw [this,Bool.and_false]
          rw [hzero] at hsm_bit;exact hsm_bit (Nat.zero_and _)
        have ⟨ht0_eq,ht2_eq,ht3_eq,_⟩:=fastPack_props hpz hpd1 hpd6 hz4
        cases hlocZ with
        | done h62=>omega
        | @step0 _ _ _ _ _ ek P rest hek hP hnewP hpwP hs5 hf1 hz5 hnext =>
          have hthr:=locMinPack_of_loc56 hpz hpd1 hpd6 hz4 hek (by omega:0<=6) ⟨fun h=>by omega,fun _=>rfl⟩
            hyz hUz hseedZ (LocChain.step0 hek hP hnewP hpwP hs5 hf1 hz5 hnext) hP (by omega)
          have hrm:Nat.land (fwdRuleMask (sc20+4*z) 0 0 z 1) (Nat.shiftLeft 1 0)≠0:=
            fwdRuleMask_bit_set (by omega) (by omega) (by omega) (fun _=>⟨rfl,rfl,by omega,hz5⟩) (fun h=>by omega)
          have hsm_bit:=expectedSmFwd_bit_set hpz hpd1 hpd6 hz4 ⟨fun h=>by omega,fun _=>⟨rfl,rfl⟩⟩
            hek (by omega) (fun _ hz1'=>hs5 hz1') hrm hthr
          rw [hfc_eq] at hsm_bit
          have hek5:ek=5:=h_ek_must5 ek hek 0 (by omega) hsm_bit
          subst hek5
          have hzlt4:z<4:=by
            by_contra hge;have hz4eq:z=4:=by omega
            have h0b:=hw5_z4 hz4eq
            rw [hz4eq] at hsm_bit h0b
            exact hsm_bit (by simpa [idx] using h0b)
          have ht0z:Nat.land (Nat.shiftRight (fastPack idx) (7+21*z)) 127<=sc20+4*z:=by
            rw [ht0_eq];exact hthr
          have hP_eq:P=pieceWords (seam5W (stepZPowW z y)) 7:=hP
          have hzc_succ:zeroChainWords y (z+1)=zeroChainWords y z++P:=by
            unfold zeroChainWords
            rw [List.range_succ,List.map_append,List.map_singleton,List.flatten_append,List.flatten_singleton,hP_eq]
          have hzp_succ:zeroChainPieces y (z+1)=zeroChainPieces y z++[P]:=by
            unfold zeroChainPieces;rw [List.range_succ,List.map_append,List.map_singleton,hP_eq]
          have hnewZ':∀ w∈zeroChainWords y (z+1),∀ u∈U,¬ u ~r w:=by
            rw [hzc_succ];intro w hw u hu
            rcases List.mem_append.mp hw with h | h;exact hnewZ w h u hu;exact hnewP w h u (List.mem_append_left _ hu)
          have hpwZ':List.Pairwise (fun a b=>¬ a ~r b) (zeroChainWords y (z+1)):=by
            rw [hzc_succ,List.pairwise_append]
            exact ⟨hpwZ,hpwP,fun a ha b hb=>hnewP b hb a (List.mem_append_right _ ha)⟩
          have hstep1:stepZ1W (stepZPowW z y)=stepZPowW (z+1) y:=by
            have:∀ n (w:List ℕ),stepZ1W (stepZPowW n w)=stepZPowW (n+1) w:=fun n=>by
              induction n with | zero=>intro w;rfl | succ n' ihn=>intro w;exact ihn (stepZ1W w)
            exact this z y
          have hseed':SeedMatch pz pd (z+1) (stepZPowW (z+1) y) (U++zeroChainWords y (z+1)):=by
            rw [←hstep1,hzc_succ,← List.append_assoc,hP_eq]
            exact seedMatch_stepZ hyz hUz hseedZ (by rwa [←hP_eq]) (by rwa [←hP_eq])
          have hnext':LocChain 56 (stepZPowW (z+1) y) (U++zeroChainWords y (z+1)) (sc20+4*(z+1)) 0 (z+1) rest:=by
            rw [hzc_succ,← List.append_assoc,show sc20+4*(z+1)=sc20+4*z+4 by omega]
            have hgl:(pieceBlkW (seam8W (stepZPowW z y) 5) 6).rotate 7=stepZPowW (z+1) y:=hstep1
            rwa [←hgl]
          rcases ih (z+1) rest (by omega) (by omega) (by omega)
              (fun j hj=>by by_cases hjz:j=z;subst hjz;exact ht0z;exact ht0 j (by omega))
              hnewZ' hpwZ' hseed' hnext' with ⟨z',d,rest',hz1',hz4',hd',hnew',hpw',hbit',hps',hloc'⟩
          refine ⟨z',d,rest',hz1',hz4',hd',hnew',hpw',hbit',?_,hloc'⟩
          simpa [hzp_succ,List.append_assoc] using hps'
        | @stepPos _ _ _ _ _ ek d P rest hek hdpos hd hP hnewP hpwP hcost hf0 hnext =>
          have hthr:=locMinPack_of_loc56 hpz hpd1 hpd6 hz4 hek hd ⟨fun h=>by omega,fun _=>rfl⟩
            hyz hUz hseedZ (LocChain.stepPos hek hdpos hd hP hnewP hpwP hcost hf0 hnext) hP (by omega)
          have hrm:Nat.land (fwdRuleMask (sc20+4*z) 0 0 z 1) (Nat.shiftLeft 1 d)≠0:=by
            refine fwdRuleMask_bit_set (by omega) (by omega) hd (fun h=>by omega) ?_
            intro _
            refine ⟨fun h=>by omega,fun _=>⟨fun h=>by omega,fun _ _=>?_,?_⟩⟩
            · rcases hf0 rfl with ⟨hza,hd1⟩
              refine ⟨by split_ifs at hza ⊢<;>omega,fun hd1eq=>by have:=hd1 hd1eq;omega⟩
            · have hd6:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
              rcases hd6 with rfl | rfl | rfl | rfl | rfl | rfl
              · have:minNscM1 1=12:=rfl;change 22<=_;omega
              · have:minNscM1 2=12:=rfl;change 31<=_;omega
              · have:minNscM1 3=12:=rfl;change 40<=_;omega
              · have:minNscM1 4=12:=rfl;change 49<=_;omega
              · have:minNscM1 5=8:=rfl;change 54<=_;omega
              · have:minNscM1 6=8:=rfl;change 63<=_;omega
          have hsm_bit:=expectedSmFwd_bit_set hpz hpd1 hpd6 hz4 ⟨fun h=>by omega,fun _=>⟨rfl,rfl⟩⟩
            hek hd (fun h=>by omega) hrm hthr
          rw [hfc_eq] at hsm_bit
          have hek5:ek=5:=h_ek_must5 ek hek d hd hsm_bit
          subst hek5
          have hd_cases:d=2\/d=3:=by
            by_contra hbad
            have hd_in:d=1\/d=4\/d=5\/d=6:=by omega
            have htb:=congrArg (fun n=>n.testBit d) hw5_114
            rw [Nat.zero_testBit] at htb
            change (_ &&& 114).testBit d=false at htb
            rw [Nat.testBit_and] at htb
            have h114:(114:ℕ).testBit d=true:=by rcases hd_in with rfl | rfl | rfl | rfl<;>decide
            rw [h114,Bool.and_true] at htb
            rw [bit_test_ne_zero] at hsm_bit;rw [htb] at hsm_bit;cases hsm_bit
          rcases hd_cases with rfl | rfl
          · have hokP:(if 2<=z then 29 else 27)<=sc20+4*z:=by
              have:=(hf0 rfl).1;split_ifs at this ⊢<;>omega
            have hc27:(if (2:ℕ)=2 then 27 else 36)<=sc20+4*z:=by
              simp only [↓reduceIte];have:minNscM1 2=12:=rfl;omega
            have htd:Nat.land (Nat.shiftRight (fastPack idx) (7+21*z+(if (2:ℕ)=2 then 7 else 14))) 127<=sc20+4*z:=by
              simp only [↓reduceIte];rw [ht2_eq];exact hthr
            have hbit:=expectedFsFwd8_bit_set hz1 hz4 (Or.inl rfl) ht0 hokP hc27 htd
            have hmw:macroWords y z 2=zeroChainWords y z++P:=by unfold macroWords;rw [hP];rfl
            refine ⟨z,2,rest,hz1,hz4,Or.inl rfl,?_,?_,hbit,?_,?_⟩
            · rw [hmw];intro w hw u hu
              rcases List.mem_append.mp hw with h | h;exact hnewZ w h u hu;exact hnewP w h u (List.mem_append_left _ hu)
            · rw [hmw,List.pairwise_append];exact ⟨hpwZ,hpwP,fun a ha b hb=>hnewP b hb a (List.mem_append_right _ ha)⟩
            · unfold macroPieces;rw [hP,List.append_assoc];rfl
            · rw [hmw,← List.append_assoc];simpa [stepZ_D_W,seam5W] using hnext
          · have hokP:(if 2<=z then 29 else 27)<=sc20+4*z:=by
              have:=(hf0 rfl).1;split_ifs at this ⊢<;>omega
            have hc36:(if (3:ℕ)=2 then 27 else 36)<=sc20+4*z:=by
              simp only [show (3:ℕ)≠2 by omega,↓reduceIte];have:minNscM1 3=12:=rfl;omega
            have htd:Nat.land (Nat.shiftRight (fastPack idx) (7+21*z+(if (3:ℕ)=2 then 7 else 14))) 127<=sc20+4*z:=by
              simp only [show (3:ℕ)≠2 by omega,↓reduceIte];rw [ht3_eq];exact hthr
            have hbit:=expectedFsFwd8_bit_set hz1 hz4 (Or.inr rfl) ht0 hokP hc36 htd
            have hmw:macroWords y z 3=zeroChainWords y z++P:=by unfold macroWords;rw [hP];rfl
            refine ⟨z,3,rest,hz1,hz4,Or.inr rfl,?_,?_,hbit,?_,?_⟩
            · rw [hmw];intro w hw u hu
              rcases List.mem_append.mp hw with h | h;exact hnewZ w h u hu;exact hnewP w h u (List.mem_append_left _ hu)
            · rw [hmw,List.pairwise_append];exact ⟨hpwZ,hpwP,fun a ha b hb=>hnewP b hb a (List.mem_append_right _ ha)⟩
            · unfold macroPieces;rw [hP,List.append_assoc];rfl
            · rw [hmw,← List.append_assoc];simpa [stepZ_D_W,seam5W] using hnext
    have hloc1':LocChain 56 (stepZPowW 1 y) (U++zeroChainWords y 1) (sc20+4*1) 0 1 rest0:=by
      rw [hzc1,hstep1_0,Nat.mul_one]
      exact hloc1
    rcases hdesc 4 1 rest0 (by omega) (by omega) (by omega)
        (fun j hj=>by have hj0:j=0:=(by omega);rw [hj0];exact ht0_0)
        (by rw [hzc1];exact hnew0) (by rw [hzc1];exact hpw0) hseed1 hloc1' with
      ⟨z,d,rest,hz1,hz4,hd,hnew,hpw,hbit,hps,hnext⟩
    refine ⟨z,d,rest,hz1,hz4,hd,hnew,hpw,?_,by simpa [hzp1] using hps,hnext⟩
    rw [fsLut8_eq hidx (by omega)];exact hbit
theorem lor_shiftLeft_comm {a b k:ℕ} :
    Nat.lor (Nat.shiftLeft a k) (Nat.shiftLeft b k)=Nat.shiftLeft (Nat.lor a b) k:=by
  apply Nat.eq_of_testBit_eq;intro i
  change ((a <<< k) ||| (b <<< k)).testBit i=((a ||| b) <<< k).testBit i
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,Nat.testBit_or]
  by_cases h:k<=i<;>simp [h]
theorem shiftLeft_shiftLeft0 (x a b:ℕ) :
    Nat.shiftLeft (Nat.shiftLeft x a) b=Nat.shiftLeft x (a+b):=by
  rw [shiftLeft_eq_mul0,shiftLeft_eq_mul0,shiftLeft_eq_mul0,Nat.pow_add,Nat.mul_assoc]
theorem lor_add_shiftLeft0 {a b k:ℕ} (ha:a<2^k) :
    Nat.lor a (Nat.shiftLeft b k)=a+b*2^k:=by
  change a ||| (b <<< k)=a+b*2^k
  rw [Nat.or_comm]
  exact (lor_shiftLeft_add0 ha).trans (Nat.add_comm _ _)
theorem packSlowSt_eq_sum {sc20 dAcc f p01 zrun pz pd s5z started curLen e19:ℕ}
    (hsc:sc20<128) (hd:dAcc<512) (hf:f<4) (hp01:p01<2)
    (hz:zrun<8) (hpz:pz<8) (hpd:pd<8) (hs5:s5z<2)
    (hst:started<2) (hcl:curLen<8) :
    packSlowSt sc20 dAcc f p01 zrun pz pd s5z started curLen e19 =
      sc20+2^7*(dAcc+2^9*(f+2^2*(p01+2^1*(zrun+2^3 *
        (pz+2^3*(pd+2^3*(s5z+2^1*(started+2^1*(curLen+2^3*e19))))))))):=by
  unfold packSlowSt
  rw [show Nat.shiftLeft e19 33=Nat.shiftLeft (Nat.shiftLeft e19 3) 30 by rw [shiftLeft_shiftLeft0],
      lor_shiftLeft_comm,lor_add_shiftLeft0 (k:=3) (by omega)]
  rw [show Nat.shiftLeft (curLen+e19*2^3) 30=Nat.shiftLeft (Nat.shiftLeft (curLen+e19*2^3) 1) 29 by rw [shiftLeft_shiftLeft0],
      lor_shiftLeft_comm,lor_add_shiftLeft0 (k:=1) (by omega)]
  rw [show Nat.shiftLeft (started+(curLen+e19*2^3)*2^1) 29=Nat.shiftLeft (Nat.shiftLeft _ 1) 28 by rw [shiftLeft_shiftLeft0],
      lor_shiftLeft_comm,lor_add_shiftLeft0 (k:=1) (by omega)]
  rw [show Nat.shiftLeft (s5z+_*2^1) 28=Nat.shiftLeft (Nat.shiftLeft _ 3) 25 by rw [shiftLeft_shiftLeft0],
      lor_shiftLeft_comm,lor_add_shiftLeft0 (k:=3) (by omega)]
  rw [show Nat.shiftLeft (pd+_*2^3) 25=Nat.shiftLeft (Nat.shiftLeft _ 3) 22 by rw [shiftLeft_shiftLeft0],
      lor_shiftLeft_comm,lor_add_shiftLeft0 (k:=3) (by omega)]
  rw [show Nat.shiftLeft (pz+_*2^3) 22=Nat.shiftLeft (Nat.shiftLeft _ 3) 19 by rw [shiftLeft_shiftLeft0],
      lor_shiftLeft_comm,lor_add_shiftLeft0 (k:=3) (by omega)]
  rw [show Nat.shiftLeft (zrun+_*2^3) 19=Nat.shiftLeft (Nat.shiftLeft _ 1) 18 by rw [shiftLeft_shiftLeft0],
      lor_shiftLeft_comm,lor_add_shiftLeft0 (k:=1) (by omega)]
  rw [show Nat.shiftLeft (p01+_*2^1) 18=Nat.shiftLeft (Nat.shiftLeft _ 2) 16 by rw [shiftLeft_shiftLeft0],
      lor_shiftLeft_comm,lor_add_shiftLeft0 (k:=2) (by omega)]
  rw [show Nat.shiftLeft (f+_*2^2) 16=Nat.shiftLeft (Nat.shiftLeft _ 9) 7 by rw [shiftLeft_shiftLeft0],
      lor_shiftLeft_comm,lor_add_shiftLeft0 (k:=9) (by omega)]
  rw [lor_add_shiftLeft0 (k:=7) (by omega)]
  simp only [Nat.mul_comm _ (2^_)]
theorem packSlowSt_unpack {sc20 dAcc f p01 zrun pz pd s5z started curLen e19:ℕ}
    (hsc:sc20<128) (hd:dAcc<512) (hf:f<4) (hp01:p01<2)
    (hz:zrun<8) (hpz:pz<8) (hpd:pd<8) (hs5:s5z<2)
    (hst:started<2) (hcl:curLen<8) :
    let sst:=packSlowSt sc20 dAcc f p01 zrun pz pd s5z started curLen e19
    Nat.land sst 127=sc20 ∧
    Nat.land (Nat.shiftRight sst 7) 511=dAcc ∧
    Nat.land (Nat.shiftRight sst 16) 3=f ∧
    Nat.land (Nat.shiftRight sst 18) 1=p01 ∧
    Nat.land (Nat.shiftRight sst 19) 7=zrun ∧
    Nat.land (Nat.shiftRight sst 22) 7=pz ∧
    Nat.land (Nat.shiftRight sst 25) 7=pd ∧
    Nat.land (Nat.shiftRight sst 28) 1=s5z ∧
    Nat.land (Nat.shiftRight sst 29) 1=started ∧
    Nat.land (Nat.shiftRight sst 30) 7=curLen ∧
    Nat.shiftRight sst 33=e19 ∧
    Nat.shiftRight sst 47=Nat.shiftRight e19 14:=by
  intro sst
  have hsum:sst=sc20+2^7*(dAcc+2^9*(f+2^2*(p01+2^1*(zrun+2^3 *
      (pz+2^3*(pd+2^3*(s5z+2^1*(started+2^1*(curLen+2^3*e19))))))))):=
    packSlowSt_eq_sum hsc hd hf hp01 hz hpz hpd hs5 hst hcl
  have hdiv_step:∀ {a b k:ℕ},a<2^k->(a+2^k*b) / 2^k=b:=fun {a b k} ha=>by
    rw [Nat.add_comm,Nat.mul_add_div (Nat.pow_pos (by omega)),Nat.div_eq_of_lt ha,Nat.add_zero]
  have hmod_step:∀ {a b k:ℕ},a<2^k->(a+2^k*b)%2^k=a:=fun {a b k} ha=>by
    rw [Nat.add_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt ha]
  have hdiv7:sst / 2^7=dAcc+2^9*(f+2^2*(p01+2^1*(zrun+2^3 *
      (pz+2^3*(pd+2^3*(s5z+2^1*(started+2^1*(curLen+2^3*e19)))))))):=by
    rw [hsum];exact hdiv_step hsc
  have hdiv16:sst / 2^16=f+2^2*(p01+2^1*(zrun+2^3 *
      (pz+2^3*(pd+2^3*(s5z+2^1*(started+2^1*(curLen+2^3*e19))))))):=by
    rw [show (16:ℕ)=7+9 by rfl,Nat.pow_add,← Nat.div_div_eq_div_mul,hdiv7];exact hdiv_step hd
  have hdiv18:sst / 2^18=p01+2^1*(zrun+2^3 *
      (pz+2^3*(pd+2^3*(s5z+2^1*(started+2^1*(curLen+2^3*e19)))))):=by
    rw [show (18:ℕ)=16+2 by rfl,Nat.pow_add,← Nat.div_div_eq_div_mul,hdiv16];exact hdiv_step hf
  have hdiv19:sst / 2^19=zrun+2^3 *
      (pz+2^3*(pd+2^3*(s5z+2^1*(started+2^1*(curLen+2^3*e19))))):=by
    rw [show (19:ℕ)=18+1 by rfl,Nat.pow_add,← Nat.div_div_eq_div_mul,hdiv18];exact hdiv_step hp01
  have hdiv22:sst / 2^22=pz+2^3 *
      (pd+2^3*(s5z+2^1*(started+2^1*(curLen+2^3*e19)))):=by
    rw [show (22:ℕ)=19+3 by rfl,Nat.pow_add,← Nat.div_div_eq_div_mul,hdiv19];exact hdiv_step hz
  have hdiv25:sst / 2^25=pd+2^3 *
      (s5z+2^1*(started+2^1*(curLen+2^3*e19))):=by
    rw [show (25:ℕ)=22+3 by rfl,Nat.pow_add,← Nat.div_div_eq_div_mul,hdiv22];exact hdiv_step hpz
  have hdiv28:sst / 2^28=s5z+2^1*(started+2^1*(curLen+2^3*e19)):=by
    rw [show (28:ℕ)=25+3 by rfl,Nat.pow_add,← Nat.div_div_eq_div_mul,hdiv25];exact hdiv_step hpd
  have hdiv29:sst / 2^29=started+2^1*(curLen+2^3*e19):=by
    rw [show (29:ℕ)=28+1 by rfl,Nat.pow_add,← Nat.div_div_eq_div_mul,hdiv28];exact hdiv_step hs5
  have hdiv30:sst / 2^30=curLen+2^3*e19:=by
    rw [show (30:ℕ)=29+1 by rfl,Nat.pow_add,← Nat.div_div_eq_div_mul,hdiv29];exact hdiv_step hst
  have hdiv33:sst / 2^33=e19:=by
    rw [show (33:ℕ)=30+3 by rfl,Nat.pow_add,← Nat.div_div_eq_div_mul,hdiv30];exact hdiv_step hcl
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [show (127:ℕ)=2^7 - 1 by decide,land_pow_sub_one0,hsum];exact hmod_step hsc
  · rw [shiftRight_eq_div0,hdiv7,show (511:ℕ)=2^9 - 1 by decide,land_pow_sub_one0];exact hmod_step hd
  · rw [shiftRight_eq_div0,hdiv16,show (3:ℕ)=2^2 - 1 by decide,land_pow_sub_one0];exact hmod_step hf
  · rw [shiftRight_eq_div0,hdiv18,show (1:ℕ)=2^1 - 1 by decide,land_pow_sub_one0];exact hmod_step hp01
  · rw [shiftRight_eq_div0,hdiv19,show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];exact hmod_step hz
  · rw [shiftRight_eq_div0,hdiv22,show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];exact hmod_step hpz
  · rw [shiftRight_eq_div0,hdiv25,show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];exact hmod_step hpd
  · rw [shiftRight_eq_div0,hdiv28,show (1:ℕ)=2^1 - 1 by decide,land_pow_sub_one0];exact hmod_step hs5
  · rw [shiftRight_eq_div0,hdiv29,show (1:ℕ)=2^1 - 1 by decide,land_pow_sub_one0];exact hmod_step hst
  · rw [shiftRight_eq_div0,hdiv30,show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];exact hmod_step hcl
  · rw [shiftRight_eq_div0,hdiv33]
  · rw [shiftRight_eq_div0,shiftRight_eq_div0,show (47:ℕ)=33+14 by rfl,Nat.pow_add,← Nat.div_div_eq_div_mul,hdiv33]
theorem packFastSt_unpack {e19 idx sc20:ℕ} (hidx:idx<30) (hsc:sc20<64) :
    let st:=Nat.lor (Nat.shiftLeft e19 11) (Nat.lor (Nat.shiftLeft idx 6) sc20)
    Nat.land st 63=sc20 ∧
    Nat.land st 2047=Nat.add (Nat.shiftLeft idx 6) sc20 ∧
    Nat.land (Nat.shiftRight st 11) 16383=Nat.land e19 16383 ∧
    Nat.shiftRight st 25=Nat.shiftRight e19 14:=by
  intro st
  have hlow:Nat.lor (Nat.shiftLeft idx 6) sc20=idx*2^6+sc20:=lor_shiftLeft_add0 hsc
  have hst:st=e19*2^11+(idx*2^6+sc20):=by
    dsimp only [st];rw [hlow,lor_shiftLeft_add0 (by omega)]
  refine ⟨?_,?_,?_,?_⟩
  · rw [hst,show (63:ℕ)=2^6 - 1 by decide,land_pow_sub_one0];omega
  · rw [hst,show (2047:ℕ)=2^11 - 1 by decide,land_pow_sub_one0,shiftLeft_eq_mul0]
    simp only [Nat.add_eq];omega
  · rw [hst,shiftRight_eq_div0,Nat.mul_comm e19 (2^11),Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (show idx*2^6+sc20<2^11 by omega),Nat.add_zero]
  · rw [hst,shiftRight_eq_div0,shiftRight_eq_div0,show (25:ℕ)=11+14 by rfl,Nat.pow_add,
        ← Nat.div_div_eq_div_mul,Nat.mul_comm e19 (2^11),Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (show idx*2^6+sc20<2^11 by omega),Nat.add_zero]
theorem fastMax_8_vals :
    fastMax 7=23/\fastMax 8=23/\fastMax 13=27/\fastMax 14=23 ∧
    fastMax 19=27/\fastMax 20=23/\fastMax 25=27/\fastMax 26=23:=by decide
def slotDef (e:ℕ):ℕ:=
  if e=0 then 0 else 7 - Nat.land (Nat.shiftRight e 24) 7
def histDefSum (h:ℕ):ℕ:=
  if h0:h=0 then 0
  else slotDef (h%2^64)+histDefSum (h / 2^64)
termination_by h
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by decide)
def histDefSumFuel:ℕ->ℕ->ℕ
  | 0,_=>0
  | n+1,h=>slotDef (Nat.land h 0xffffffffffffffff)+histDefSumFuel n (Nat.shiftRight h 64)
theorem histDefSum_zero:histDefSum 0=0:=by
  unfold histDefSum;rfl
theorem histDefSum_eq_fuel:∀ n h,h<2^(n*64)->histDefSum h=histDefSumFuel n h
  | 0,h,hlt=>by
    have h0:h=0:=by simp at hlt;omega
    subst h0;exact histDefSum_zero
  | n+1,h,hlt=>by
    by_cases h0:h=0
    · subst h0
      rw [histDefSum_zero]
      unfold histDefSumFuel
      have hsd0:slotDef (Nat.land 0 0xffffffffffffffff)=0:=rfl
      have hshr0:Nat.shiftRight 0 64=0:=rfl
      rw [hsd0,hshr0,Nat.zero_add,← histDefSum_eq_fuel n 0 (Nat.pow_pos (by omega)),histDefSum_zero]
    · conv_lhs=>unfold histDefSum
      simp only [h0,↓reduceDIte]
      unfold histDefSumFuel
      rw [show (0xffffffffffffffff:ℕ)=2^64 - 1 by decide,land_pow_sub_one0,shiftRight_eq_div0]
      have hdiv_lt:h / 2^64<2^(n*64):=by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        have hpow:2^((n+1)*64)=2^(n*64)*2^64:=by rw [←Nat.pow_add];congr 1;omega
        rwa [←hpow]
      rw [histDefSum_eq_fuel n (h / 2^64) hdiv_lt]
theorem histDefSum_pushHist {ent hist:ℕ} (hent:ent<2^64) :
    histDefSum (pushHist ent hist)=slotDef ent+histDefSum hist:=by
  have hpush:pushHist ent hist=hist*2^64+ent:=by
    unfold pushHist;exact lor_shiftLeft_add0 hent
  rw [hpush]
  by_cases h0:hist*2^64+ent=0
  · have he0:ent=0:=by omega
    have hh0:hist=0:=by omega
    subst he0;subst hh0;rw [h0,histDefSum_zero];rfl
  · conv_lhs=>unfold histDefSum
    simp only [h0,↓reduceDIte]
    have hmod:(hist*2^64+ent)%2^64=ent:=by
      rw [Nat.mul_comm hist,Nat.mul_add_mod,Nat.mod_eq_of_lt hent]
    have hdiv:(hist*2^64+ent) / 2^64=hist:=by
      rw [Nat.mul_comm hist,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hent,Nat.add_zero]
    rw [hmod,hdiv]
theorem histDefSum_appendHist :
    ∀ (curLen curHist hist:ℕ),curHist<2^(curLen*64) →
      histDefSum (appendHist curLen curHist hist)=histDefSum curHist+histDefSum hist
  | 0,curHist,hist,hcl=>by
    have h0:curHist=0:=by simp at hcl;omega
    subst h0;unfold appendHist;simp [histDefSum_zero]
  | curLen+1,curHist,hist,hcl=>by
    have hmod_lt:curHist%2^64<2^64:=Nat.mod_lt _ (by omega)
    have hdiv_lt:curHist / 2^64<2^(curLen*64):=by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      have hpow:2^((curLen+1)*64)=2^(curLen*64)*2^64:=by
        rw [←Nat.pow_add];congr 1;omega
      rwa [←hpow]
    have hsplit:curHist=pushHist (curHist%2^64) (curHist / 2^64):=by
      unfold pushHist;rw [lor_shiftLeft_add0 hmod_lt,Nat.mul_comm];exact (Nat.div_add_mod curHist (2^64)).symm
    have happ:appendHist (curLen+1) curHist hist =
        pushHist (curHist%2^64) (appendHist curLen (curHist / 2^64) hist):=by
      unfold appendHist pushHist
      rw [show Nat.shiftLeft (curLen+1) 6=(curLen+1)*64 by rw [shiftLeft_eq_mul0];omega,
          show Nat.shiftLeft curLen 6=curLen*64 by rw [shiftLeft_eq_mul0];omega,
          lor_shiftLeft_add0 hcl,lor_shiftLeft_add0 hdiv_lt,lor_shiftLeft_add0 hmod_lt]
      have hpow:2^((curLen+1)*64)=2^(curLen*64)*2^64:=by
        rw [←Nat.pow_add];congr 1;omega
      rw [hpow]
      have hdm:=Nat.div_add_mod curHist (2^64)
      calc hist*(2^(curLen*64)*2^64)+curHist
          = hist*2^(curLen*64)*2^64+(2^64*(curHist / 2^64)+curHist%2^64):=by
            rw [hdm,Nat.mul_assoc]
        _=(hist*2^(curLen*64)+curHist / 2^64)*2^64+curHist%2^64:=by ring
    rw [happ,histDefSum_pushHist hmod_lt,histDefSum_appendHist curLen (curHist / 2^64) hist hdiv_lt]
    conv_rhs=>rw [hsplit,histDefSum_pushHist hmod_lt]
    omega
theorem slotDef_packSlowEnt {p:List ℕ} (hp:PermW 8 p) {lim:ℕ} (hl:lim<=7) :
    slotDef (packSlowEnt (enc8 p) lim (inv32 (unseam5 (enc8 p))))=7 - lim:=by
  unfold slotDef packSlowEnt
  have hplt:=enc8_lt_of_permW hp
  rw [lor_shiftLeft_add0 (k:=24) hplt,show (0x40000000:ℕ)=Nat.shiftLeft 1 30 by decide,
      lor_shiftLeft_add0 (k:=30) (by omega),lor_shiftLeft_add0 (k:=32) (by omega)]
  have hne:inv32 (unseam5 (enc8 p))*2^32+(1*2^30+(lim*2^24+enc8 p))≠0:=by omega
  simp only [hne,↓reduceIte,shiftRight_eq_div0,show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0]
  have hval:(inv32 (unseam5 (enc8 p))*2^32+(1*2^30+(lim*2^24+enc8 p))) / 2^24%2^3=lim:=by
    have h1:2^32=2^24*2^8:=by decide
    have h2:2^30=2^24*2^6:=by decide
    rw [h1,h2];omega
  rw [hval]
theorem slotDef_packMacroEnt {y0:List ℕ} (hy0:PermW 8 y0) {zLim limLast:ℕ}
    (hz:zLim<=5) (h1:1<=limLast) (h7:limLast<=7) :
    slotDef (packMacroEnt (enc8 y0) zLim limLast (inv32 (enc8 y0)))=7 - limLast:=by
  unfold slotDef packMacroEnt
  have hylt:=enc8_lt_of_permW hy0
  rw [lor_shiftLeft_add0 (k:=24) hylt,lor_shiftLeft_add0 (k:=27) (by omega),
      lor_shiftLeft_add0 (k:=32) (by omega)]
  have hne:inv32 (enc8 y0)*2^32+(zLim*2^27+(limLast*2^24+enc8 y0))≠0:=by omega
  simp only [hne,↓reduceIte,shiftRight_eq_div0,show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0]
  have hval:(inv32 (enc8 y0)*2^32+(zLim*2^27+(limLast*2^24+enc8 y0))) / 2^24%2^3=limLast:=by
    have h1':2^32=2^24*2^8:=by decide
    have h2':2^27=2^24*2^3:=by decide
    rw [h1',h2'];omega
  rw [hval]
theorem histDefSum_rootEnt02:histDefSum rootEnt02=0:=by
  rw [histDefSum_eq_fuel 1 rootEnt02 (by decide)];decide
def piecesDefSum (Ps:List (List (List ℕ))):ℕ:=
  (Ps.map (fun P=>7 - P.length)).sum
def piecesEndSc (sc20:ℕ):List (List (List ℕ))->ℕ
  | []=>sc20
  | P::rest=>piecesEndSc (sc20+4 - 9*(7 - P.length)) rest
theorem piecesDefSum_macroPieces {y:List ℕ} {z d:ℕ} (hd:d<=6) (rest:List (List (List ℕ))) :
    piecesDefSum (macroPieces y z d++rest)=d+piecesDefSum rest:=by
  have hz0:∀ k,(zeroChainPieces y k).map (fun P=>7 - P.length)=List.replicate k 0:=fun k=>by
    unfold zeroChainPieces;rw [List.map_map]
    induction k with
    | zero=>rfl
    | succ k' ih =>
      rw [List.range_succ,List.map_append,List.map_singleton,List.replicate_succ',ih]
      simp [pieceWords]
  have hsum0:∀ k,((zeroChainPieces y k).map (fun P=>7 - P.length)).sum=0:=fun k=>by
    rw [hz0];induction k with | zero=>rfl | succ k' ih=>simp [List.replicate_succ,ih]
  unfold piecesDefSum macroPieces
  rw [List.append_assoc,List.map_append,List.sum_append,hsum0,Nat.zero_add,
      List.cons_append,List.nil_append,List.map_cons,List.sum_cons,pieceWords_length]
  omega
theorem piecesEndSc_macroPieces {y:List ℕ} {sc20 z d:ℕ} (hd:d<=6) (rest:List (List (List ℕ))) :
    piecesEndSc sc20 (macroPieces y z d++rest)=piecesEndSc (sc20+4*z+4 - 9*d) rest:=by
  have hzc:∀ k sc (tl:List (List (List ℕ))),
      piecesEndSc sc (zeroChainPieces y k++tl)=piecesEndSc (sc+4*k) tl:=by
    intro k;induction k with
    | zero=>intro sc tl;simp [zeroChainPieces]
    | succ k' ih =>
      intro sc tl
      unfold zeroChainPieces
      rw [List.range_succ,List.map_append,List.map_singleton,List.append_assoc,List.singleton_append]
      change piecesEndSc sc (zeroChainPieces y k'++pieceWords (seam5W (stepZPowW k' y)) 7::tl)=_
      rw [ih,piecesEndSc,pieceWords_length]
      simp only [Nat.sub_self,Nat.mul_zero,Nat.sub_zero,show sc+4*k'+4=sc+4*(k'+1) by omega]
  unfold macroPieces
  rw [List.append_assoc,List.singleton_append,hzc,piecesEndSc,pieceWords_length,show 7 - (7 - d)=d by omega]
inductive FwdChain:List ℕ->List (List ℕ)->ℕ->ℕ->ℕ->ℕ->ℕ->List (List (List ℕ))->Prop where
  | done {y U sc20 zrun} :
      56<=sc20->sc20<128 →
      FwdChain y U sc20 0 0 zrun 1 []
  | step0 {y U sc20 f zrun ek P rest} :
      sc20<128->ek<6 →
      P=pieceWords (seam8W y ek) 7 →
      (∀ w∈P,∀ u∈U,¬ u ~r w) →
      List.Pairwise (fun a b=>¬ a ~r b) P →
      (1<=zrun->ek=5)->f≠1->zrun<5 →
      FwdChain ((pieceBlkW (seam8W y ek) 6).rotate 7) (U++P) (sc20+4) 0 0 (zrun+1) 1 rest →
      FwdChain y U sc20 f 0 zrun 1 (P::rest)
  | stepPos {y U sc20 f p01 zrun started ek d P rest} :
      sc20<128->ek<6->1<=d->d<=6 →
      P=pieceWords (seam8W y ek) (7 - d) →
      (∀ w∈P,∀ u∈U,¬ u ~r w) →
      List.Pairwise (fun a b=>¬ a ~r b) P →
      (started=0->(if d=1 then 36 else if d=2 then 31 else if d=3 then 40 else if d=4 then 49 else if d=5 then 54 else 63)<=sc20+4) →
      (started=1 →
        (p01=1->2<=d) ∧
        (p01=0->f=0->(if 2<=zrun then 29 else 27)<=sc20/\(d=1->36<=sc20+4)) ∧
        (if d=1 then 22 else if d=2 then 31 else if d=3 then 40 else if d=4 then 49 else if d=5 then 54 else 63)<=sc20+4) →
      FwdChain ((pieceBlkW (seam8W y ek) (6 - d)).rotate 7) (U++P) (sc20+4 - 9*d)
        (if started=0\/f=0 then (if 2<=d then 2 else 1) else (if 2<=d then 2 else f))
        (if (started=0\/f=0)/\d=1 then 1 else 0) 0 1 rest →
      FwdChain y U sc20 f p01 zrun started (P::rest)
theorem fwdChain_sc20_lt {y U sc20 f p01 zrun started Ps}
    (h:FwdChain y U sc20 f p01 zrun started Ps):sc20<128:=by
  cases h with
  | done _ h128=>exact h128
  | step0 h128=>exact h128
  | stepPos h128=>exact h128
theorem fwdChain_to_locChain {y U sc20 f p01 zrun Ps}
    (hf0p:f=0->p01=0)
    (h:FwdChain y U sc20 f p01 zrun 1 Ps):LocChain 56 y U sc20 f zrun Ps:=by
  generalize hst:(1:ℕ)=st at h
  induction h with
  | done h62=>exact LocChain.done h62
  | @step0 y U sc20 f zrun ek P rest _ hek hP hnew hpw hs5 hf1 hz5 _ ih =>
    exact LocChain.step0 hek hP hnew hpw hs5 hf1 hz5 (ih (fun _=>rfl) rfl)
  | @stepPos y U sc20 f p01 zrun started ek d P rest _ hek hd1 hd6 hP hnew hpw _ hst1 _ ih =>
    subst hst
    rcases hst1 rfl with ⟨_,hf0,hbd⟩
    have hcost:9*d+minNscM1 d<sc20+4:=by
      have hd_cases:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
      rcases hd_cases with rfl | rfl | rfl | rfl | rfl | rfl
      · have:minNscM1 1=12:=rfl;simp only [↓reduceIte] at hbd;omega
      · have:minNscM1 2=12:=rfl;simp only [show (2:ℕ)≠1 by omega,↓reduceIte] at hbd;omega
      · have:minNscM1 3=12:=rfl;simp only [show (3:ℕ)≠1 by omega,show (3:ℕ)≠2 by omega,↓reduceIte] at hbd;omega
      · have:minNscM1 4=12:=rfl;simp only [show (4:ℕ)≠1 by omega,show (4:ℕ)≠2 by omega,show (4:ℕ)≠3 by omega,↓reduceIte] at hbd;omega
      · have:minNscM1 5=8:=rfl;simp only [show (5:ℕ)≠1 by omega,show (5:ℕ)≠2 by omega,show (5:ℕ)≠3 by omega,show (5:ℕ)≠4 by omega,↓reduceIte] at hbd;omega
      · have:minNscM1 6=8:=rfl;simp only [show (6:ℕ)≠1 by omega,show (6:ℕ)≠2 by omega,show (6:ℕ)≠3 by omega,show (6:ℕ)≠4 by omega,show (6:ℕ)≠5 by omega,↓reduceIte] at hbd;omega
    have hnf_eq:(if (1:ℕ)=0\/f=0 then (if 2<=d then 2 else 1) else (if 2<=d then 2 else f)) =
        (if f=0 then (if 2<=d then 2 else 1) else (if 2<=d then 2 else f)):=by simp
    refine LocChain.stepPos hek (by omega) hd6 hP hnew hpw hcost ?_ ?_
    · intro hfz;rcases hf0 (hf0p hfz) hfz with ⟨hza,hd1c⟩
      exact ⟨by split_ifs at hza ⊢<;>omega,fun hd1eq=>by have:=hd1c hd1eq;omega⟩
    · rw [←hnf_eq]
      refine ih (fun hnf0=>?_) rfl
      split_ifs at hnf0<;>omega
theorem fwdChain_drop_macro {y U sc20 z d rest}
    (hy:PermW 8 y) (hz1:1<=z) (hz4:z<=4) (hd:d=2\/d=3)
    (h:FwdChain y U sc20 2 0 0 1 (macroPieces y z d++rest)) :
    (if d=2 then 31 else 40)<=sc20+4*z+4 ∧
    FwdChain (stepZ_D_W z d y) (U++macroWords y z d) (sc20+4*z+4 - 9*d) 2 0 0 1 rest:=by
  have hdropZ:∀ (k:ℕ) (z0:ℕ) (tl:List (List (List ℕ))),
      z0+k=z →
      FwdChain (stepZPowW z0 y) (U++zeroChainWords y z0) (sc20+4*z0) (if z0=0 then 2 else 0) 0 z0 1
        ((List.range k).map (fun i=>pieceWords (seam5W (stepZPowW (z0+i) y)) 7)++tl) →
      FwdChain (stepZPowW z y) (U++zeroChainWords y z) (sc20+4*z) 0 0 z 1 tl:=by
    intro k;induction k with
    | zero =>
      intro z0 tl hzk hf
      have hz0:z0=z:=by omega
      subst z0
      simp only [List.range_zero,List.map_nil,List.nil_append,show z≠0 by omega,↓reduceIte] at hf
      exact hf
    | succ k' ih =>
      intro z0 tl hzk hf
      rw [range_succ_cons,List.map_cons,List.cons_append,Nat.add_zero] at hf
      generalize hfz_def:(if z0=0 then 2 else 0)=fz at hf
      cases hf with
      | @stepPos _ _ _ _ _ _ _ ek' d' _ _ _ _ hd1' _ hP' =>
        have hlen:=congrArg List.length hP'
        simp [pieceWords] at hlen;omega
      | @step0 _ _ _ _ _ ek' _ _ _ hek' hP' _ _ _ _ _ hnext =>
        have hek5:ek'=5:=by
          have hhd:seam8W (stepZPowW z0 y) 5=seam8W (stepZPowW z0 y) ek':=by
            have h1:=congrArg (fun l:List (List ℕ)=>l.headD []) hP'
            change (pieceWords (seam8W (stepZPowW z0 y) 5) 7).headD []=(pieceWords (seam8W (stepZPowW z0 y) ek') 7).headD [] at h1
            have hpw_hd:∀ p,(pieceWords p 7).headD []=p:=fun _=>rfl
            rwa [hpw_hd,hpw_hd] at h1
          exact (seam8W_inj (permW_stepZPowW hy z0) (by omega) hek' hhd).symm
        subst hek5
        have hzc_succ:zeroChainWords y (z0+1)=zeroChainWords y z0++pieceWords (seam5W (stepZPowW z0 y)) 7:=by
          unfold zeroChainWords;rw [List.range_succ,List.map_append,List.map_singleton,List.flatten_append,List.flatten_singleton]
        have hstep1:stepZ1W (stepZPowW z0 y)=stepZPowW (z0+1) y:=by
          have:∀ n (w:List ℕ),stepZ1W (stepZPowW n w)=stepZPowW (n+1) w:=fun n=>by
            induction n with | zero=>intro w;rfl | succ n' ihn=>intro w;exact ihn (stepZ1W w)
          exact this z0 y
        have hmap_eq:(List.range k').map (fun i=>pieceWords (seam5W (stepZPowW (z0+(i+1)) y)) 7) =
            (List.range k').map (fun i=>pieceWords (seam5W (stepZPowW (z0+1+i) y)) 7):=by
          apply List.map_congr_left;intro i _;rw [show z0+(i+1)=z0+1+i by omega]
        have hnext':FwdChain (stepZPowW (z0+1) y) (U++zeroChainWords y (z0+1)) (sc20+4*(z0+1))
            (if z0+1=0 then 2 else 0) 0 (z0+1) 1
            ((List.range k').map (fun i=>pieceWords (seam5W (stepZPowW (z0+1+i) y)) 7)++tl):=by
          rw [hzc_succ,← List.append_assoc,show sc20+4*(z0+1)=sc20+4*z0+4 by omega,
              show (if z0+1=0 then 2 else 0)=0 by simp,← hmap_eq]
          have hgl:(pieceBlkW (seam8W (stepZPowW z0 y) 5) 6).rotate 7=stepZPowW (z0+1) y:=hstep1
          rw [←hgl]
          simpa only [List.map_map,Function.comp_def] using hnext
        exact ih (z0+1) tl (by omega) hnext'
  have h1:FwdChain (stepZPowW z y) (U++zeroChainWords y z) (sc20+4*z) 0 0 z 1
      (pieceWords (seam5W (stepZPowW z y)) (7 - d)::rest):=by
    refine hdropZ z 0 (pieceWords (seam5W (stepZPowW z y)) (7 - d)::rest) (by omega) ?_
    simpa [macroPieces,zeroChainPieces,zeroChainWords,stepZPowW] using h
  cases h1 with
  | @step0 _ _ _ _ _ _ _ _ _ _ hP' =>
    have hlen:=congrArg List.length hP'
    simp [pieceWords] at hlen;omega
  | @stepPos _ _ _ _ _ _ _ ek' d' _ _ _ hek' hd1' hd6' hP' _ _ _ hst1 hnext =>
    have hd_eq:d'=d:=by
      have hlen:=congrArg List.length hP'
      simp [pieceWords] at hlen;omega
    subst d'
    have hek5:ek'=5:=by
      have hhd:seam8W (stepZPowW z y) 5=seam8W (stepZPowW z y) ek':=by
        have h1':=congrArg (fun l:List (List ℕ)=>l.headD []) hP'
        change (pieceWords (seam8W (stepZPowW z y) 5) (7 - d)).headD []=(pieceWords (seam8W (stepZPowW z y) ek') (7 - d)).headD [] at h1'
        have hpw_hd:∀ p k,0<k->(pieceWords p k).headD []=p:=fun p k hk=>by
          cases k with | zero=>omega | succ m=>rw [pieceWords,range_succ_cons];rfl
        rwa [hpw_hd _ _ (by omega),hpw_hd _ _ (by omega)] at h1'
      exact (seam8W_inj (permW_stepZPowW hy z) (by omega) hek' hhd).symm
    subst hek5
    have hbd:=(hst1 rfl).2.2
    have hbd':(if d=2 then 31 else 40)<=sc20+4*z+4:=by
      rcases hd with rfl | rfl<;>simpa using hbd
    have hnf2:(if (1:ℕ)=0\/(0:ℕ)=0 then (if 2<=d then 2 else 1) else (if 2<=d then 2 else 0))=2:=by
      rcases hd with rfl | rfl<;>rfl
    have hnp0:(if ((1:ℕ)=0\/(0:ℕ)=0)/\d=1 then 1 else 0)=0:=by
      rcases hd with rfl | rfl<;>rfl
    rw [hnf2,hnp0] at hnext
    exact ⟨hbd',by simpa [stepZ_D_W,macroWords,seam5W,List.append_assoc] using hnext⟩
theorem sCol_mask_bit_set {sCol d:ℕ} (hs:sCol<7) (hd:d<=6) (hle:7 - d<=sCol) :
    (Nat.sub 128 (Nat.shiftLeft 1 (Nat.sub 7 sCol))).testBit d=true:=by
  have hall:∀ s<7,∀ k ≤ 6,7 - k ≤ s->(Nat.sub 128 (Nat.shiftLeft 1 (Nat.sub 7 s))).testBit k=true:=by decide
  exact hall sCol hs d hd hle
theorem hyb_mask_bit_set {ek d:ℕ} (hek:ek<6) (hd:d<=6) (hne:¬ (ek=5/\d=0)) :
    (0x3f7ffffffff:ℕ).testBit (7*ek+d)=true:=by
  have hall:∀ e<6,∀ k ≤ 6,¬ (e=5/\k=0)->(0x3f7ffffffff:ℕ).testBit (7*e+k)=true:=by decide
  exact hall ek hek d hd hne
theorem rep6_zrun_mask_bit_set {ek d:ℕ} (hek:ek<6) (hd:d<=6) (h:d=0->ek=5) :
    (0x3ffefdfbf7e:ℕ).testBit (7*ek+d)=true:=by
  have hall:∀ e<6,∀ k ≤ 6,(k=0->e=5)->(0x3ffefdfbf7e:ℕ).testBit (7*e+k)=true:=by decide
  exact hall ek hek d hd h
theorem bif_lt_128 {c:Bool} {a b:ℕ} (ha:a<128) (hb:b<128):(bif c then a else b)<128:=by
  cases c<;>assumption
theorem lor_lt_128 {a b:ℕ} (ha:a<128) (hb:b<128):Nat.lor a b<128:=
  Nat.or_lt_two_pow (n:=7) ha hb
theorem fwdRuleMask_lt_128 (sc20 f p01 zrun started:ℕ) :
    fwdRuleMask sc20 f p01 zrun started<128:=by
  unfold fwdRuleMask
  simp only [N8Line1Local.cond_rec]
  exact bif_lt_128
    (lor_lt_128 (bif_lt_128 (by omega) (by omega))
      (lor_lt_128 (bif_lt_128 (by omega) (by omega))
        (lor_lt_128 (bif_lt_128 (by omega) (by omega))
          (lor_lt_128 (bif_lt_128 (by omega) (by omega))
            (lor_lt_128 (bif_lt_128 (by omega) (by omega)) (bif_lt_128 (by omega) (by omega)))))))
    (bif_lt_128
      (lor_lt_128 (bif_lt_128 (by omega) (by omega))
        (lor_lt_128 (bif_lt_128 (by omega) (by omega))
          (lor_lt_128 (bif_lt_128 (by omega) (by omega))
            (lor_lt_128 (bif_lt_128 (by omega) (by omega)) (bif_lt_128 (by omega) (by omega))))))
      (bif_lt_128
        (lor_lt_128 (bif_lt_128 (by omega) (bif_lt_128 (by omega) (by omega)))
          (lor_lt_128 (bif_lt_128 (by omega) (by omega))
            (lor_lt_128 (bif_lt_128 (by omega) (by omega))
              (lor_lt_128 (bif_lt_128 (by omega) (by omega))
                (lor_lt_128 (bif_lt_128 (by omega) (by omega))
                  (lor_lt_128 (bif_lt_128 (by omega) (by omega)) (bif_lt_128 (by omega) (by omega))))))))
        (bif_lt_128 (by omega) (bif_lt_128 (by omega) (by omega)))))
theorem dfaStep_0 (q:ℕ):dfaStep 0 q=dfaStep0 q:=rfl
theorem dfaStep_1 (q:ℕ):dfaStep 1 q=dfaStep1 q:=rfl
theorem dfaStep_2 (q:ℕ):dfaStep 2 q=dfaStep2 q:=rfl
theorem dfaStep_3 (q:ℕ):dfaStep 3 q=dfaStep3 q:=rfl
theorem dfaStep_4 (q:ℕ):dfaStep 4 q=dfaStep4 q:=rfl
theorem dfaStep_5 (q:ℕ):dfaStep 5 q=dfaStep5 q:=rfl
theorem dfaStep_6 (q:ℕ):dfaStep 6 q=dfaStep6 q:=rfl
theorem dfaStep_7 (q:ℕ):dfaStep 7 q=dfaStep7 q:=rfl
theorem slowFwdM42_eq_true {sc20 f p01 zrun pz pd s5z started:ℕ}
    (huse:(Nat.beq started 1&&Nat.beq s5z 1&&Nat.ble 1 pd&&Nat.ble pd 6 &&
      Nat.ble zrun 4&&Nat.ble 8 sc20&&Nat.ble sc20 66)=true) :
    slowFwdM42 sc20 f p01 zrun pz pd s5z started =
      let pzC:=sel(Nat.ble pz 4,pz,4)
      let fc:=sel(Nat.beq zrun 0,sel(Nat.beq f 2,2,p01),Nat.add zrun 2)
      smProbe56 (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 7 (Nat.add (Nat.mul 6 pzC) (Nat.sub pd 1))) fc) 6) (Nat.sub sc20 8)):=by
  unfold slowFwdM42;dsimp only;rw [N8Line1Local.cond_rec,huse];rfl
theorem slowFwdM42_eq_false_0 {sc20 f p01 zrun pz pd s5z started:ℕ}
    (huse:(Nat.beq started 1&&Nat.beq s5z 1&&Nat.ble 1 pd&&Nat.ble pd 6 &&
      Nat.ble zrun 4&&Nat.ble 8 sc20&&Nat.ble sc20 66)=false)
    (hz1:Nat.ble 1 zrun=false) :
    slowFwdM42 sc20 f p01 zrun pz pd s5z started =
      Nat.mul (fwdRuleMask sc20 f p01 zrun started) 0x810204081:=by
  unfold slowFwdM42;dsimp only;rw [N8Line1Local.cond_rec,huse,Bool.cond_false,N8Line1Local.cond_rec,hz1,Bool.cond_false]
theorem slowFwdM42_eq_false_1 {sc20 f p01 zrun pz pd s5z started:ℕ}
    (huse:(Nat.beq started 1&&Nat.beq s5z 1&&Nat.ble 1 pd&&Nat.ble pd 6 &&
      Nat.ble zrun 4&&Nat.ble 8 sc20&&Nat.ble sc20 66)=false)
    (hz1:Nat.ble 1 zrun=true) :
    slowFwdM42 sc20 f p01 zrun pz pd s5z started =
      Nat.land (Nat.mul (fwdRuleMask sc20 f p01 zrun started) 0x810204081) 0x3ffefdfbf7e:=by
  unfold slowFwdM42;dsimp only;rw [N8Line1Local.cond_rec,huse,Bool.cond_false,N8Line1Local.cond_rec,hz1,Bool.cond_true]
theorem rep6_zrun_bit_set {rm ek d:ℕ} (hrm_lt:rm<128) (hek:ek<6) (hd:d<=6)
    (hrm:Nat.land rm (Nat.shiftLeft 1 d)≠0) (hz_ek:d=0->ek=5) :
    Nat.land (Nat.land (Nat.shiftRight (Nat.land (Nat.mul rm 0x810204081) 0x3ffefdfbf7e) (Nat.mul 7 ek)) 127)
      (Nat.shiftLeft 1 d)≠0:=by
  rw [bit_test_ne_zero] at hrm ⊢
  change (((Nat.mul rm 0x810204081 &&& 0x3ffefdfbf7e) >>> (7*ek)) &&& 127).testBit d=true
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_and]
  have h127:(127:ℕ).testBit d=true:=by
    have:(127:ℕ)=2^7 - 1:=by decide
    rw [this,Nat.testBit_two_pow_sub_one];exact decide_eq_true (by omega)
  have hmask:=rep6_zrun_mask_bit_set hek hd hz_ek
  have hraw:(Nat.mul rm 0x810204081).testBit (7*ek+d)=true:=by
    have heq:=mul_rep6_ek_extract hrm_lt hek
    have htb:=congrArg (fun n=>n.testBit d) heq
    change (((Nat.mul rm 0x810204081) >>> (7*ek)) &&& 127).testBit d=rm.testBit d at htb
    rw [Nat.testBit_and,Nat.testBit_shiftRight,h127,Bool.and_true] at htb
    rw [htb];exact hrm
  rw [hraw,hmask,h127];rfl
theorem hyb_mask_extract {m42 ek d:ℕ} (hek:ek<6) (hd:d<=6) (hne:¬ (ek=5/\d=0))
    (hbit:Nat.land (Nat.land (Nat.shiftRight m42 (Nat.mul 7 ek)) 127) (Nat.shiftLeft 1 d)≠0) :
    Nat.land (Nat.land (Nat.shiftRight (Nat.land m42 0x3f7ffffffff) (Nat.mul 7 ek)) 127) (Nat.shiftLeft 1 d)≠0:=by
  rw [bit_test_ne_zero] at hbit ⊢
  change (((m42 &&& 0x3f7ffffffff) >>> (7*ek)) &&& 127).testBit d=true
  change ((m42 >>> (7*ek)) &&& 127).testBit d=true at hbit
  rw [Nat.testBit_and,Nat.testBit_shiftRight] at hbit
  rw [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_and]
  rw [hyb_mask_bit_set hek hd hne,Bool.and_true];exact hbit
theorem checkSmCell56_ok {idx fc:ℕ} (hidx:idx<30) (hfc:fc<7):checkSmCell56 idx fc=true:=by
  have hrow:∀ s,s<=idx->idx<s+5->checkSmRange56 s 5=true->checkSmCell56 idx fc=true:=fun s hs1 hs2 hr=>by
    unfold checkSmRange56 at hr
    have h1:=nat_rec_range (P:=fun i=>
      @Nat.rec (fun _=>Nat->Bool) (fun _=>true)
        (fun _ ihf fc'=>checkSmCell56 i fc'&&ihf (Nat.add fc' 1)) 7 0) 5 s idx hr hs1 hs2
    exact nat_rec_range (P:=fun fc'=>checkSmCell56 idx fc') 7 0 fc h1 (by omega) hfc
  by_cases h5:idx<5
  · exact hrow 0 (by omega) h5 smLut56_ok_0
  · by_cases h10:idx<10
    · exact hrow 5 (by omega) h10 smLut56_ok_1
    · by_cases h15:idx<15
      · exact hrow 10 (by omega) h15 smLut56_ok_2
      · by_cases h20:idx<20
        · exact hrow 15 (by omega) h20 smLut56_ok_3
        · by_cases h25:idx<25
          · exact hrow 20 (by omega) h25 smLut56_ok_4
          · exact hrow 25 (by omega) (by omega) smLut56_ok_5
theorem bit_shr_one_iff {m k:ℕ}:
    Nat.land (Nat.shiftRight m k) 1≠0<->m.testBit k=true:=by
  constructor
  · intro h
    by_contra hf
    have hfalse:m.testBit k=false:=Bool.eq_false_iff.mpr hf
    apply h;apply Nat.eq_of_testBit_eq;intro i
    rw [Nat.zero_testBit];change ((m >>> k) &&& 1).testBit i=false
    rw [Nat.testBit_and,Nat.testBit_shiftRight]
    cases i with
    | zero=>simp [hfalse]
    | succ j =>
      have h1:(1:ℕ).testBit (j+1)=false:=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide:1<2^1) (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h1]
  · intro ht h0
    have htb:=congrArg (fun n=>n.testBit 0) h0
    rw [Nat.zero_testBit] at htb
    change ((m >>> k) &&& 1).testBit 0=false at htb
    rw [Nat.testBit_and,Nat.testBit_shiftRight] at htb
    simp [ht] at htb
theorem smProbe56_bit_set {pz pd sc20 f p01 zrun ek d:ℕ}
    (hpz:pz<=4) (hpd1:1<=pd) (hpd6:pd<=6) (hz:zrun<=4) (h8:8<=sc20) (h66:sc20<=66)
    (hf:(zrun=0->(f=2/\p01=0)\/(f=1/\p01=1))/\(1<=zrun->f=0/\p01=0))
    (hek:ek<6) (hd:d<=6) (hz_ek:d=0->1<=zrun->ek=5)
    (hrm:Nat.land (fwdRuleMask sc20 f p01 zrun 1) (Nat.shiftLeft 1 d)≠0)
    (hthr:Nat.land (Nat.shiftRight (locMinPack56 (pz*30+(pd - 1)*5+zrun)) (7*(7*ek+d))) 127<=sc20) :
    let idx:=pz*6+(pd - 1)
    let fc:=sel(Nat.beq zrun 0,sel(Nat.beq f 2,2,p01),Nat.add zrun 2)
    Nat.land (Nat.land (Nat.shiftRight (smProbe56 (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 7 idx) fc) 6) (Nat.sub sc20 8))) (Nat.mul 7 ek)) 127)
      (Nat.shiftLeft 1 d)≠0:=by
  set idx:=pz*6+(pd - 1)
  set fc:=sel(Nat.beq zrun 0,sel(Nat.beq f 2,2,p01),Nat.add zrun 2)
  have hfc_eqs:fc<7/\sel(Nat.ble 3 fc,Nat.sub fc 2,0)=zrun/\sel(Nat.ble 3 fc,0,sel(Nat.beq fc 2,2,1))=f/\sel(Nat.beq fc 1,1,0)=p01:=by
    by_cases hz0:zrun=0
    · subst hz0
      rcases hf.1 rfl with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · have hfc2:fc=2:=rfl;rw [hfc2];exact ⟨by omega,rfl,rfl,rfl⟩
      · have hfc1:fc=1:=rfl;rw [hfc1];exact ⟨by omega,rfl,rfl,rfl⟩
    · rcases hf.2 (by omega) with ⟨rfl,rfl⟩
      have hfc_z:fc=zrun+2:=by dsimp only [fc];rw [N8Line1Local.cond_rec,beq_false_ne hz0];rfl
      rw [hfc_z]
      refine ⟨by omega,?_,?_,?_⟩
      · rw [N8Line1Local.cond_rec,Nat.ble_eq.mpr (by omega:3<=zrun+2)];simp [Nat.sub_eq]
      · rw [N8Line1Local.cond_rec,Nat.ble_eq.mpr (by omega:3<=zrun+2)];rfl
      · rw [N8Line1Local.cond_rec,beq_false_ne (by omega:zrun+2≠1)];rfl
  have hcell:=checkSmCell56_ok (show idx<30 by omega) hfc_eqs.1
  unfold checkSmCell56 at hcell;dsimp only at hcell
  have hdiv:Nat.div idx 6=pz:=show (pz*6+(pd - 1)) / 6=pz by omega
  have hmod:Nat.add (Nat.mod idx 6) 1=pd:=show (pz*6+(pd - 1))%6+1=pd by omega
  rw [hdiv,hmod,hfc_eqs.2.1,hfc_eqs.2.2.1,hfc_eqs.2.2.2] at hcell
  have hsc:=nat_rec_range (P:=fun scOff=>
    let sc20':=Nat.add scOff 8
    let m:=smProbe56 (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 7 idx) fc) 6) scOff)
    let rm:=fwdRuleMask sc20' f p01 zrun 1
    let okEk (ek':Nat):Bool:=
      @Nat.rec (fun _=>Nat->Bool) (fun _=>true)
        (fun _ ihd d'=>
          let mm:=Nat.add (Nat.mul 7 ek') d'
          let thr:=Nat.land (Nat.shiftRight (locMinPack56 (Nat.add (Nat.mul 30 pz) (Nat.add (Nat.mul 5 (Nat.sub pd 1)) zrun))) (Nat.mul 7 mm)) 127
          let allowed:=Nat.ble thr sc20'&&
            !(Nat.beq d' 0&&Nat.ble 1 zrun&& !(Nat.beq ek' 5))&&
            !(Nat.beq (Nat.land (Nat.shiftRight rm d') 1) 0)
          let got:= !(Nat.beq (Nat.land (Nat.shiftRight m mm) 1) 0)
          sel(allowed,got,true)&&ihd (Nat.add d' 1)) 7 0
    okEk 0&&okEk 1&&okEk 2&&okEk 3&&okEk 4&&okEk 5) 59 0 (sc20 - 8) hcell (by omega) (by omega)
  have hsc_eq:Nat.add (sc20 - 8) 8=sc20:=show sc20 - 8+8=sc20 by omega
  have hsub_eq:sc20 - 8=Nat.sub sc20 8:=rfl
  rw [hsc_eq,hsub_eq] at hsc
  simp only [Bool.and_eq_true] at hsc
  have hEk : (@Nat.rec (fun _=>Nat->Bool) (fun _=>true)
    (fun _ ihd d'=>
      let mm:=Nat.add (Nat.mul 7 ek) d'
      let thr:=Nat.land (Nat.shiftRight (locMinPack56 (Nat.add (Nat.mul 30 pz) (Nat.add (Nat.mul 5 (Nat.sub pd 1)) zrun))) (Nat.mul 7 mm)) 127
      let allowed:=Nat.ble thr sc20&&
        !(Nat.beq d' 0&&Nat.ble 1 zrun&& !(Nat.beq ek 5))&&
        !(Nat.beq (Nat.land (Nat.shiftRight (fwdRuleMask sc20 f p01 zrun 1) d') 1) 0)
      let got:= !(Nat.beq (Nat.land (Nat.shiftRight (smProbe56 (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 7 idx) fc) 6) (Nat.sub sc20 8))) mm) 1) 0)
      sel(allowed,got,true)&&ihd (Nat.add d' 1)) 7 0) = true := by
    have h6:ek=0\/ek=1\/ek=2\/ek=3\/ek=4\/ek=5:=by omega
    rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsc.1.1.1.1.1
    · exact hsc.1.1.1.1.2
    · exact hsc.1.1.1.2
    · exact hsc.1.1.2
    · exact hsc.1.2
    · exact hsc.2
  have hd_ok:=nat_rec_range (P:=fun d'=>
    let mm:=Nat.add (Nat.mul 7 ek) d'
    let thr:=Nat.land (Nat.shiftRight (locMinPack56 (Nat.add (Nat.mul 30 pz) (Nat.add (Nat.mul 5 (Nat.sub pd 1)) zrun))) (Nat.mul 7 mm)) 127
    let allowed:=Nat.ble thr sc20&&
      !(Nat.beq d' 0&&Nat.ble 1 zrun&& !(Nat.beq ek 5))&&
      !(Nat.beq (Nat.land (Nat.shiftRight (fwdRuleMask sc20 f p01 zrun 1) d') 1) 0)
    let got:= !(Nat.beq (Nat.land (Nat.shiftRight (smProbe56 (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 7 idx) fc) 6) (Nat.sub sc20 8))) mm) 1) 0)
    sel(allowed,got,true)) 7 0 d hEk (by omega) (by omega)
  have hkey_eq:Nat.add (Nat.mul 30 pz) (Nat.add (Nat.mul 5 (Nat.sub pd 1)) zrun)=pz*30+(pd - 1)*5+zrun:=by
    simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq];omega
  have hmm_eq:Nat.add (Nat.mul 7 ek) d=7*ek+d:=by simp only [Nat.add_eq,Nat.mul_eq]
  have h7mm_eq:Nat.mul 7 (7*ek+d)=7*(7*ek+d):=rfl
  dsimp only at hd_ok
  rw [hkey_eq,hmm_eq,h7mm_eq] at hd_ok
  have hall_t:(Nat.ble (Nat.land (Nat.shiftRight (locMinPack56 (pz*30+(pd - 1)*5+zrun)) (7*(7*ek+d))) 127) sc20 &&
      !(Nat.beq d 0 && Nat.ble 1 zrun && !(Nat.beq ek 5)) &&
      !(Nat.beq (Nat.land (Nat.shiftRight (fwdRuleMask sc20 f p01 zrun 1) d) 1) 0))=true:=by
    simp only [Bool.and_eq_true,Bool.not_eq_true']
    refine ⟨⟨Nat.ble_eq.mpr hthr,?_,⟩,?_⟩
    · cases hd0:Nat.beq d 0 with
      | false=>simp
      | true =>
        cases hz1:Nat.ble 1 zrun with
        | false=>simp
        | true =>
          have hek5:=hz_ek (Nat.eq_of_beq_eq_true hd0) (Nat.le_of_ble_eq_true hz1)
          rw [hek5];rfl
    · apply beq_false_ne
      exact bit_shr_one_iff.mpr (bit_test_ne_zero.mp hrm)
  rw [N8Line1Local.cond_rec,hall_t] at hd_ok;dsimp only [Bool.cond_true] at hd_ok
  have hgot:Nat.land (Nat.shiftRight (smProbe56 (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 7 idx) fc) 6) (Nat.sub sc20 8))) (7*ek+d)) 1≠0:=
    ne_of_beq_false0 (by simpa using hd_ok)
  have htb:=bit_shr_one_iff.mp hgot
  rw [bit_test_ne_zero]
  change (((smProbe56 _ >>> (7*ek)) &&& 127).testBit d)=true
  rw [Nat.testBit_and,Nat.testBit_shiftRight,htb]
  have h127:(127:ℕ).testBit d=true:=by
    have:(127:ℕ)=2^7 - 1:=by decide
    rw [this,Nat.testBit_two_pow_sub_one];exact decide_eq_true (by omega)
  rw [h127];rfl
theorem slowFwdM42_bit_set {sc20 f p01 zrun pz pd s5z started ek d:ℕ}
    {y:List ℕ} {U:List (List ℕ)} {P:List (List ℕ)} {rest:List (List (List ℕ))}
    (hpz:pz<=4) (hpd6:pd<=6) (hs5:s5z<=1) (hst:started<=1) (hp01:p01<=1)
    (hek:ek<6) (hd:d<=6)
    (hf_rel:started=1->(zrun=0->(f=2/\p01=0)\/(f=1/\p01=1))/\(1<=zrun->f=0/\p01=0))
    (hseed:started=1->s5z=1->1<=pd/\SeedMatch pz pd zrun y U)
    (hz_ek:d=0->1<=zrun->ek=5)
    (hy:PermW 8 y) (hU:∀ u∈U,PermW 8 u)
    (hP:P=pieceWords (seam8W y ek) (7 - d))
    (hfc:FwdChain y U sc20 f p01 zrun started (P::rest))
    (hrm:Nat.land (fwdRuleMask sc20 f p01 zrun started) (Nat.shiftLeft 1 d)≠0) :
    Nat.land (Nat.land (Nat.shiftRight (slowFwdM42 sc20 f p01 zrun pz pd s5z started) (Nat.mul 7 ek)) 127)
      (Nat.shiftLeft 1 d)≠0:=by
  cases huse:(Nat.beq started 1&&Nat.beq s5z 1&&Nat.ble 1 pd&&Nat.ble pd 6 &&
      Nat.ble zrun 4&&Nat.ble 8 sc20&&Nat.ble sc20 66) with
  | true =>
    have huse_orig:=huse
    simp only [Bool.and_eq_true] at huse
    have hst1:started=1:=Nat.eq_of_beq_eq_true huse.1.1.1.1.1.1
    have hs51:s5z=1:=Nat.eq_of_beq_eq_true huse.1.1.1.1.1.2
    have hpd1:1<=pd:=Nat.le_of_ble_eq_true huse.1.1.1.1.2
    have hz4:zrun<=4:=Nat.le_of_ble_eq_true huse.1.1.2
    have h8:8<=sc20:=Nat.le_of_ble_eq_true huse.1.2
    have h66:sc20<=66:=Nat.le_of_ble_eq_true huse.2
    subst hst1;subst hs51
    have hf_r:=hf_rel rfl
    rw [slowFwdM42_eq_true huse_orig];dsimp only
    have hpzC:sel(Nat.ble pz 4,pz,4)=pz:=by rw [N8Line1Local.cond_rec,Nat.ble_eq.mpr hpz];rfl
    have hidx_eq:Nat.add (Nat.mul 6 pz) (Nat.sub pd 1)=pz*6+(pd - 1):=by
      simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq];omega
    rw [hpzC,hidx_eq]
    have hloc:=fwdChain_to_locChain (fun hf0=>by
      by_cases hz0:zrun=0
      · rcases hf_r.1 hz0 with ⟨h2,_⟩ | ⟨h1,_⟩<;>omega
      · exact (hf_r.2 (by omega)).2) hfc
    have hf_cond:(zrun=0->f=1\/f=2)/\(1<=zrun->f=0):=
      ⟨fun hz0=>by rcases hf_r.1 hz0 with ⟨h2,_⟩ | ⟨h1,_⟩;exact Or.inr h2;exact Or.inl h1,
       fun hz1=>(hf_r.2 hz1).1⟩
    have hthr:=locMinPack56_sound hpz hpd1 hpd6 hz4 hek hd hf_cond hy hU (hseed rfl rfl).2 hloc hP
    exact smProbe56_bit_set hpz hpd1 hpd6 hz4 h8 h66 hf_r hek hd hz_ek hrm hthr
  | false =>
    cases hz1:Nat.ble 1 zrun with
    | false =>
      rw [slowFwdM42_eq_false_0 huse hz1,mul_rep6_ek_extract (fwdRuleMask_lt_128 _ _ _ _ _) hek];exact hrm
    | true =>
      rw [slowFwdM42_eq_false_1 huse hz1]
      exact rep6_zrun_bit_set (fwdRuleMask_lt_128 _ _ _ _ _) hek hd hrm (fun hd0=>hz_ek hd0 (Nat.le_of_ble_eq_true hz1))
theorem inHits22_spec {y sc20 curLen curHist hist:ℕ}
    (h:inHits22 y sc20 curLen curHist hist=true) :
    ∃ i<22,∃ hr:HitRec,hits22[i]?=some hr ∧
      hr.y=y/\hr.sc20=sc20/\hr.curLen=curLen/\hr.curHist=curHist/\hr.hist=hist:=by
  unfold inHits22 at h
  rcases List.any_eq_true.mp h with ⟨hr,hmem,hcond⟩
  rcases List.mem_iff_getElem.mp hmem with ⟨i,hi,rfl⟩
  have hlen:hits22.length=22:=by decide
  simp only [Bool.and_eq_true] at hcond
  refine ⟨i,by omega,hits22[i],List.getElem?_eq_getElem hi,
    Nat.eq_of_beq_eq_true hcond.1.1.1.1,Nat.eq_of_beq_eq_true hcond.1.1.1.2,
    Nat.eq_of_beq_eq_true hcond.1.1.2,Nat.eq_of_beq_eq_true hcond.1.2,
    Nat.eq_of_beq_eq_true hcond.2⟩
structure FwdSlowInv (sst yEnc curY0 curHist hist sc20 f p01 zrun pz pd s5z started curLen e19 dAcc:ℕ)
    (y:List ℕ) (U:List (List ℕ)):Prop where
  hsst:sst=packSlowSt sc20 0 f p01 zrun pz pd s5z started curLen e19
  hyEnc:yEnc=enc8 y
  hyP:PermW 8 y
  hUP:∀ u∈U,PermW 8 u
  h8:8<=sc20
  h128:sc20<128
  hf:f<=2
  hp01:p01<=1
  hz:zrun<=5
  hpz:pz<=4
  hpd:pd<=6
  hs5:s5z<=1
  hst:started<=1
  hcl:curLen<=5
  hclLt:curHist<2^(curLen*64)
  hcurV:HistValid curHist U
  hhistV:HistValid hist U
  hcurDef:histDefSum curHist=0
  hhistDef:histDefSum hist=dAcc
  hst0:started=0->f=0/\p01=0/\zrun=2/\curLen=0/\curHist=0/\s5z=0 ∧
    ∃ yInit,PermW 8 yInit/\y=stepZPowW 2 yInit ∧
      (∀ w∈zeroChainWords yInit 2,w∈U)/\List.Pairwise (fun a b=>¬ a ~r b) (zeroChainWords yInit 2)
  hst1:started=1 →
    (zrun=0->(f=2/\p01=0)\/(f=1/\p01=1)) ∧
    (1<=zrun->f=0/\p01=0) ∧
    curLen=zrun
  hs5_1:started=1->s5z=1 →
    1<=pd/\SeedMatch pz pd zrun y U ∧
    (curLen=0->DfaInv e19 y U) ∧
    (0<curLen->∃ y0,PermW 8 y0/\curY0=enc8 y0/\y=stepZPowW curLen y0 ∧
      (∀ w∈zeroChainWords y0 curLen,w∈U) ∧
      List.Pairwise (fun a b=>¬ a ~r b) (zeroChainWords y0 curLen) ∧
      DfaInv e19 y0 U)
theorem zeroChainWords_tail4 {y0:List ℕ} (hy0:PermW 8 y0) :
    ∀ w∈zeroChainWords (stepZ1W y0) 4,w∈zeroChainWords y0 5:=by
  intro w hw
  unfold zeroChainWords at hw ⊢
  rcases List.mem_flatten.mp hw with ⟨L,hL,hwL⟩
  rcases List.mem_map.mp hL with ⟨j,hj,rfl⟩
  have hj4:j<4:=List.mem_range.mp hj
  exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨j+1,List.mem_range.mpr (by omega),rfl⟩,hwL⟩
theorem zeroChainWords_tail4_pw {y0:List ℕ}
    (hpw:List.Pairwise (fun a b=>¬ a ~r b) (zeroChainWords y0 5)) :
    List.Pairwise (fun a b=>¬ a ~r b) (zeroChainWords (stepZ1W y0) 4):=by
  have heq:zeroChainWords y0 5=pieceWords (seam5W y0) 7++zeroChainWords (stepZ1W y0) 4:=by
    unfold zeroChainWords;rw [range_succ_cons,List.map_cons,List.flatten_cons]
    simp only [stepZPowW,List.map_map,Function.comp_def]
  rw [heq,List.pairwise_append] at hpw
  exact hpw.2.1
def excBlkPos (d p:ℕ):ℕ:=
  match d with
  | 1=>excBlk5 p
  | 2=>excBlk4 p
  | 3=>excBlk3 p
  | 4=>excBlk2 p
  | 5=>excBlk1 p
  | _=>excBlk0 p
theorem excBlk_pos_eq {p:List ℕ} (hp:PermW 8 p) {d:ℕ} (hd1:1<=d) (hd6:d<=6) :
    excBlkPos d (enc8 p)=enc8 ((pieceBlkW p (6 - d)).rotate 7):=by
  have h1:=excBlk_of_deficit hp hd6
  have hd_c:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
  rcases hd_c with rfl | rfl | rfl | rfl | rfl | rfl<;>exact h1.symm
theorem fwdWalk_hit :
    ∀ (fuel:ℕ),
      (∀ {st yEnc hist pz pd sc20 e19 dAcc:ℕ} {y:List ℕ} {U:List (List ℕ)} {Ps:List (List (List ℕ))},
        st=Nat.lor (Nat.shiftLeft e19 11) (Nat.lor (Nat.shiftLeft (pz*6+(pd - 1)) 6) sc20) →
        yEnc=enc8 y->PermW 8 y->(∀ u∈U,PermW 8 u) →
        pz<=4->1<=pd->pd<=6->sc20<64 →
        HistValid hist U->histDefSum hist=dAcc →
        SeedMatch pz pd 0 y U->DfaInv e19 y U →
        (sc20<fastMax (pz*6+(pd - 1)) ∨
          (8 ≤ sc20/\sc20<fastZ1Max (pz*6+(pd - 1))/\∃ P0 rest0,Ps=P0::rest0/\P0=pieceWords (seam5W y) 7)) →
        FwdChain y U sc20 2 0 0 1 Ps →
        (SafeFwdPair fuel).1 st yEnc hist →
        ∃ hr∈hits48All,
          hr.sc20=piecesEndSc sc20 Ps ∧
          histDefSum hr.hist=dAcc+piecesDefSum Ps ∧
          HistValid hr.curHist (U++Ps.flatten) ∧
          HistValid hr.hist (U++Ps.flatten)) ∧
      (∀ {sst yEnc curY0 curHist hist sc20 f p01 zrun pz pd s5z started curLen e19 dAcc:ℕ}
          {y:List ℕ} {U:List (List ℕ)} {Ps:List (List (List ℕ))},
        FwdSlowInv sst yEnc curY0 curHist hist sc20 f p01 zrun pz pd s5z started curLen e19 dAcc y U →
        FwdChain y U sc20 f p01 zrun started Ps →
        (SafeFwdPair fuel).2 sst yEnc curY0 curHist hist →
        ∃ hr∈hits48All,
          hr.sc20=piecesEndSc sc20 Ps ∧
          histDefSum hr.hist=dAcc+piecesDefSum Ps ∧
          HistValid hr.curHist (U++Ps.flatten) ∧
          HistValid hr.hist (U++Ps.flatten))
  | 0=>⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ h=>False.elim h,fun _ _ h=>False.elim h⟩
  | fuel+1 =>
    let ⟨ihF,ihS⟩:=fwdWalk_hit fuel
    ⟨fun {st yEnc hist pz pd sc20 e19 dAcc y U Ps} hst hyEnc hy hU hpz hpd1 hpd6 hsc64 hH hDef hseed hdfa hfast hfc hsafe=>by
      subst hst;subst hyEnc
      set idx:=pz*6+(pd - 1)
      have hidx:idx<30:=by omega
      have ⟨hland63,hland2047,hshr11,hshr25⟩:=packFastSt_unpack (e19:=e19) hidx hsc64
      dsimp only [SafeFwdPair] at hsafe
      rw [hland63,hland2047,hshr25] at hsafe
      have hloc:=fwdChain_to_locChain (fun h=>by omega) hfc
      have hdecomp:∃ z,∃ d,∃ rest:List (List (List ℕ)),1 ≤ z/\z ≤ 4/\(d=2\/d=3) ∧
          (∀ w∈macroWords y z d,∀ u∈U,¬ u ~r w) ∧
          List.Pairwise (fun a b=>¬ a ~r b) (macroWords y z d) ∧
          Nat.land (Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft idx 6) sc20) 3)) 255)
            (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))≠0 ∧
          Ps=macroPieces y z d++rest:=by
        rcases hfast with hfm | ⟨h8,hfz,P0,rest0,rfl,hP0⟩
        · rcases fastMode_decompose hpz hpd1 hpd6 hfm hy hU hseed hloc with ⟨z,d,rest,hz1,hz4,hd,hnew,hpw,hbit,hps,_⟩
          exact ⟨z,d,rest,hz1,hz4,hd,hnew,hpw,hbit,hps⟩
        · rcases hybZ1_decompose hpz hpd1 hpd6 h8 hfz hy hU hseed hP0 hloc with ⟨z,d,rest,hz1,hz4,hd,hnew,hpw,hbit,hps,_⟩
          exact ⟨z,d,rest,hz1,hz4,hd,hnew,hpw,hbit,hps⟩
      rcases hdecomp with ⟨z,d,rest,hz1,hz4,hd,hnew,hpw,hbit,hps⟩
      have hstep_child :
          SafeFwdChild (SafeFwdPair fuel).1 (SafeFwdPair fuel).2
            (Nat.lor (Nat.shiftLeft e19 11) (Nat.lor (Nat.shiftLeft idx 6) sc20)) (enc8 y) hist z d →
          ∃ hr∈hits48All,
            hr.sc20=piecesEndSc sc20 Ps ∧
            histDefSum hr.hist=dAcc+piecesDefSum Ps ∧
            HistValid hr.curHist (U++Ps.flatten) ∧
            HistValid hr.hist (U++Ps.flatten):=by
        intro hch
        subst hps
        have ⟨hbd_sc,hfc'⟩:=fwdChain_drop_macro hy hz1 hz4 hd hfc
        have hsc_ge:9*d+13<=sc20+4*z+4:=by
          rcases hd with rfl | rfl<;>simp only [↓reduceIte,show (3:ℕ)≠2 by omega] at hbd_sc<;>omega
        have hU':∀ u∈U++macroWords y z d,PermW 8 u:=by
          intro u hu;rcases List.mem_append.mp hu with h | h
          · exact hU u h
          · rcases List.mem_append.mp h with hz' | hd'
            · rcases List.mem_flatten.mp hz' with ⟨L,hL,huL⟩
              rcases List.mem_map.mp hL with ⟨j,_,rfl⟩
              rcases List.mem_map.mp huL with ⟨s,hs,rfl⟩
              exact permW_pieceBlkW (permW_seam5W (permW_stepZPowW hy j)) (List.mem_range.mp hs)
            · rcases List.mem_map.mp hd' with ⟨s,hs,rfl⟩
              exact permW_pieceBlkW (permW_seam5W (permW_stepZPowW hy z)) (by have:=List.mem_range.mp hs;omega)
        have hH':HistValid (pushHist (packMacroEnt (enc8 y) z (7 - d) (inv32 (enc8 y))) hist) (U++macroWords y z d):=
          histValid_pushHist (packMacroEnt_lt hy (by omega) (by omega))
            (macro_ent_valid hy hz1 hz4 hd) (histValid_mono hH (fun u hu=>List.mem_append_left _ hu))
        have hDef':histDefSum (pushHist (packMacroEnt (enc8 y) z (7 - d) (inv32 (enc8 y))) hist)=dAcc+d:=by
          rw [histDefSum_pushHist (packMacroEnt_lt hy (by omega) (by omega)),
              slotDef_packMacroEnt hy (by omega) (by omega) (by omega),hDef];omega
        have hseed':SeedMatch z d 0 (stepZ_D_W z d y) (U++macroWords y z d):=
          seedMatch_of_macro hz1 hz4 (by omega) (by omega) hy (fun w hw=>List.mem_append_right _ hw) hpw
        have hhy:=enc8_lt_of_permW hy
        have hpack:=packMacroEnt_eq_off (enc8 y) z d hhy hz1 hz4 hd
        have hsd:=stepZ_D_W_enc8 hy
        have hfm8:=fastMax_8_vals
        have hflat:U++(macroPieces y z d++rest).flatten=(U++macroWords y z d)++rest.flatten:=by
          rw [List.flatten_append,macroPieces_flatten,List.append_assoc]
        have hsc_end:=piecesEndSc_macroPieces (y:=y) (sc20:=sc20) (z:=z) (d:=d) (by omega) rest
        have hdef_end:=piecesDefSum_macroPieces (y:=y) (z:=z) (d:=d) (by omega) rest
        have hgo:∀ (a thr base:ℕ),a<8->a / 2+1=z->a%2+2=d →
            thr=fastMax (z*6+(d - 1))+9*d - 4*z - 4 →
            base+sc20=(z*6+(d - 1))*64+(sc20+4*z+4 - 9*d) →
            (if sc20<thr then
              (SafeFwdPair fuel).1 (Nat.lor (Nat.shiftLeft (dfaStep a (Nat.land e19 16383)) 11) (Nat.add base sc20))
                (enc8 (stepZ_D_W z d y)) (pushHist (packMacroEnt (enc8 y) z (7 - d) (inv32 (enc8 y))) hist)
            else
              (SafeFwdPair fuel).2 (packSlowSt (sc20+4*z+4 - 9*d) 0 2 0 0 z d 1 1 0 (dfaStep a (Nat.land e19 16383)))
                (enc8 (stepZ_D_W z d y)) 0 0 (pushHist (packMacroEnt (enc8 y) z (7 - d) (inv32 (enc8 y))) hist)) →
            ∃ hr∈hits48All,
              hr.sc20=piecesEndSc sc20 (macroPieces y z d++rest) ∧
              histDefSum hr.hist=dAcc+piecesDefSum (macroPieces y z d++rest) ∧
              HistValid hr.curHist (U++(macroPieces y z d++rest).flatten) ∧
              HistValid hr.hist (U++(macroPieces y z d++rest).flatten):=by
          intro a thr base ha haz had hthr hbase hbr
          have hdfa':DfaInv (dfaStep a (Nat.land e19 16383)) (stepZ_D_W z d y) (U++macroWords y z d):=
            dfaInv_step ha hy hdfa (by rw [haz,had]) (fun u hu=>List.mem_append_left _ hu)
              (by rw [haz,had];exact fun w hw=>List.mem_append_right _ hw) (by rw [haz,had];exact hpw)
          have hfm_le:fastMax (z*6+(d - 1))<=27:=fastMax_le_27 (by omega)
          rw [hsc_end,hdef_end,hflat,show dAcc+(d+piecesDefSum rest)=(dAcc+d)+piecesDefSum rest by omega]
          by_cases hlt:sc20<thr
          · simp only [hlt,↓reduceIte] at hbr
            have hnsc_lt:sc20+4*z+4 - 9*d<fastMax (z*6+(d - 1)):=by omega
            have hst_eq:Nat.add base sc20=Nat.lor (Nat.shiftLeft (z*6+(d - 1)) 6) (sc20+4*z+4 - 9*d):=by
              rw [lor_shiftLeft_add0 (by omega:sc20+4*z+4 - 9*d<2^6)];simp only [Nat.add_eq];omega
            rw [hst_eq] at hbr
            exact ihF rfl rfl (permW_stepZ_D_W hy z (by omega)) hU' hz4 (by omega) (by omega) (by omega)
              hH' hDef' hseed' hdfa' (Or.inl hnsc_lt) hfc' hbr
          · simp only [hlt,↓reduceIte] at hbr
            refine ihS ⟨rfl,rfl,permW_stepZ_D_W hy z (by omega),hU',by omega,by omega,
              by omega,by omega,by omega,hz4,by omega,by omega,by omega,by omega,by decide,
              histValid_zero _,hH',histDefSum_zero,hDef',fun h=>by omega,
              fun _=>⟨fun _=>Or.inl ⟨rfl,rfl⟩,fun h=>by omega,rfl⟩,
              fun _ _=>⟨by omega,hseed',fun _=>hdfa',fun h=>by omega⟩⟩ hfc' hbr
        unfold SafeFwdChild at hch;dsimp only at hch;rw [hland63,hshr11] at hch
        have hz4c:z=1\/z=2\/z=3\/z=4:=by omega
        rcases hz4c with rfl | rfl | rfl | rfl<;>rcases hd with rfl | rfl
        · rw [←dfaStep_0,← hsd.1,show Nat.lor (Nat.shiftLeft hist 64) (Nat.lor (Nat.shiftLeft (inv32 (enc8 y)) 32) (Nat.lor 0xd000000 (enc8 y)))=pushHist (packMacroEnt (enc8 y) 1 (7 - 2) (inv32 (enc8 y))) hist by rw [hpack];rfl,show Nat.sub sc20 10=sc20+4*1+4 - 9*2 by simp only [Nat.sub_eq];omega] at hch
          exact hgo 0 33 438 (by omega) rfl rfl (by rw [show 1*6+(2 - 1)=7 by decide,hfm8.1]) (by omega) hch
        · rw [←dfaStep_1,← hsd.2.1,show Nat.lor (Nat.shiftLeft hist 64) (Nat.lor (Nat.shiftLeft (inv32 (enc8 y)) 32) (Nat.lor 0xc000000 (enc8 y)))=pushHist (packMacroEnt (enc8 y) 1 (7 - 3) (inv32 (enc8 y))) hist by rw [hpack];rfl,show Nat.sub sc20 19=sc20+4*1+4 - 9*3 by simp only [Nat.sub_eq];omega] at hch
          exact hgo 1 42 493 (by omega) rfl rfl (by rw [show 1*6+(3 - 1)=8 by decide,hfm8.2.1]) (by omega) hch
        · rw [←dfaStep_2,← hsd.2.2.1,show Nat.lor (Nat.shiftLeft hist 64) (Nat.lor (Nat.shiftLeft (inv32 (enc8 y)) 32) (Nat.lor 0x15000000 (enc8 y)))=pushHist (packMacroEnt (enc8 y) 2 (7 - 2) (inv32 (enc8 y))) hist by rw [hpack];rfl,show Nat.sub sc20 6=sc20+4*2+4 - 9*2 by simp only [Nat.sub_eq];omega] at hch
          exact hgo 2 33 826 (by omega) rfl rfl (by rw [show 2*6+(2 - 1)=13 by decide,hfm8.2.2.1]) (by omega) hch
        · rw [←dfaStep_3,← hsd.2.2.2.1,show Nat.lor (Nat.shiftLeft hist 64) (Nat.lor (Nat.shiftLeft (inv32 (enc8 y)) 32) (Nat.lor 0x14000000 (enc8 y)))=pushHist (packMacroEnt (enc8 y) 2 (7 - 3) (inv32 (enc8 y))) hist by rw [hpack];rfl,show Nat.sub sc20 15=sc20+4*2+4 - 9*3 by simp only [Nat.sub_eq];omega] at hch
          exact hgo 3 38 881 (by omega) rfl rfl (by rw [show 2*6+(3 - 1)=14 by decide,hfm8.2.2.2.1]) (by omega) hch
        · rw [←dfaStep_4,← hsd.2.2.2.2.1,show Nat.lor (Nat.shiftLeft hist 64) (Nat.lor (Nat.shiftLeft (inv32 (enc8 y)) 32) (Nat.lor 0x1d000000 (enc8 y)))=pushHist (packMacroEnt (enc8 y) 3 (7 - 2) (inv32 (enc8 y))) hist by rw [hpack];rfl,show Nat.sub sc20 2=sc20+4*3+4 - 9*2 by simp only [Nat.sub_eq];omega] at hch
          exact hgo 4 29 1214 (by omega) rfl rfl (by rw [show 3*6+(2 - 1)=19 by decide,hfm8.2.2.2.2.1]) (by omega) hch
        · rw [←dfaStep_5,← hsd.2.2.2.2.2.1,show Nat.lor (Nat.shiftLeft hist 64) (Nat.lor (Nat.shiftLeft (inv32 (enc8 y)) 32) (Nat.lor 0x1c000000 (enc8 y)))=pushHist (packMacroEnt (enc8 y) 3 (7 - 3) (inv32 (enc8 y))) hist by rw [hpack];rfl,show Nat.sub sc20 11=sc20+4*3+4 - 9*3 by simp only [Nat.sub_eq];omega] at hch
          exact hgo 5 34 1269 (by omega) rfl rfl (by rw [show 3*6+(3 - 1)=20 by decide,hfm8.2.2.2.2.2.1]) (by omega) hch
        · rw [←dfaStep_6,← hsd.2.2.2.2.2.2.1,show Nat.lor (Nat.shiftLeft hist 64) (Nat.lor (Nat.shiftLeft (inv32 (enc8 y)) 32) (Nat.lor 0x25000000 (enc8 y)))=pushHist (packMacroEnt (enc8 y) 4 (7 - 2) (inv32 (enc8 y))) hist by rw [hpack];rfl,show Nat.add sc20 2=sc20+4*4+4 - 9*2 by simp only [Nat.add_eq];omega] at hch
          exact hgo 6 25 1602 (by omega) rfl rfl (by rw [show 4*6+(2 - 1)=25 by decide,hfm8.2.2.2.2.2.2.1]) (by omega) hch
        · rw [←dfaStep_7,← hsd.2.2.2.2.2.2.2,show Nat.lor (Nat.shiftLeft hist 64) (Nat.lor (Nat.shiftLeft (inv32 (enc8 y)) 32) (Nat.lor 0x24000000 (enc8 y)))=pushHist (packMacroEnt (enc8 y) 4 (7 - 3) (inv32 (enc8 y))) hist by rw [hpack];rfl,show Nat.sub sc20 7=sc20+4*4+4 - 9*3 by simp only [Nat.sub_eq];omega] at hch
          exact hgo 7 30 1657 (by omega) rfl rfl (by rw [show 4*6+(3 - 1)=26 by decide,hfm8.2.2.2.2.2.2.2]) (by omega) hch
      have hmask_to_child:∀ m,
          Nat.land m (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))≠0 →
          SafeFwdMask (SafeFwdPair fuel).1 (SafeFwdPair fuel).2 m
            (Nat.lor (Nat.shiftLeft e19 11) (Nat.lor (Nat.shiftLeft idx 6) sc20)) (enc8 y) hist →
          SafeFwdChild (SafeFwdPair fuel).1 (SafeFwdPair fuel).2
            (Nat.lor (Nat.shiftLeft e19 11) (Nat.lor (Nat.shiftLeft idx 6) sc20)) (enc8 y) hist z d:=by
        intro m hmb hmk
        have hz4c:z=1\/z=2\/z=3\/z=4:=by omega
        rcases hz4c with rfl | rfl | rfl | rfl<;>rcases hd with rfl | rfl
        · exact hmk.1 (by simpa using hmb)
        · exact hmk.2.1 (by simpa using hmb)
        · exact hmk.2.2.1 (by simpa using hmb)
        · exact hmk.2.2.2.1 (by simpa using hmb)
        · exact hmk.2.2.2.2.1 (by simpa using hmb)
        · exact hmk.2.2.2.2.2.1 (by simpa using hmb)
        · exact hmk.2.2.2.2.2.2.1 (by simpa using hmb)
        · exact hmk.2.2.2.2.2.2.2 (by simpa using hmb)
      rcases hsafe with hd_prune | hm8_0 | hmask | ⟨md,km,hcoll,hmask⟩
      · exact False.elim (dfa_prune_contra hy hU hdfa hd_prune hloc)
      · rw [hm8_0] at hbit;exact False.elim (hbit (Nat.zero_and _))
      · exact hstep_child (hmask_to_child _ hbit hmask)
      · have hkm_bit:Nat.land km (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))≠0:=fun h0 =>
          macro_entColl_contra hy hU (hH md (entCollFast_anc_ne_zero hcoll)) hz1 hz4 hd hnew hcoll h0
        have hboth:Nat.land (Nat.land (Nat.land (Nat.shiftRight fsLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft idx 6) sc20) 3)) 255) km)
            (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))≠0:=by
          rw [bit_test_ne_zero] at hbit hkm_bit ⊢
          change (_ &&& km).testBit _=true;rw [Nat.testBit_and,hbit,hkm_bit];rfl
        exact hstep_child (hmask_to_child _ hboth hmask),
     fun {sst yEnc curY0 curHist hist sc20 f p01 zrun pz pd s5z started curLen e19 dAcc y U Ps} hinv hfc hsafe=>by
      have ⟨u_sc,_,u_f,u_p01,u_z,u_pz,u_pd,u_s5,u_st,u_cl,u_e19,u_ms⟩:=
        packSlowSt_unpack (sc20:=sc20) (dAcc:=0) (f:=f) (p01:=p01) (zrun:=zrun)
          (pz:=pz) (pd:=pd) (s5z:=s5z) (started:=started) (curLen:=curLen) (e19:=e19)
          hinv.h128 (by omega) (Nat.lt_of_le_of_lt hinv.hf (by omega)) (Nat.lt_of_le_of_lt hinv.hp01 (by omega))
          (Nat.lt_of_le_of_lt hinv.hz (by omega)) (Nat.lt_of_le_of_lt hinv.hpz (by omega))
          (Nat.lt_of_le_of_lt hinv.hpd (by omega)) (Nat.lt_of_le_of_lt hinv.hs5 (by omega))
          (Nat.lt_of_le_of_lt hinv.hst (by omega)) (Nat.lt_of_le_of_lt hinv.hcl (by omega))
      rw [←hinv.hsst] at u_sc u_f u_p01 u_z u_pz u_pd u_s5 u_st u_cl u_e19 u_ms
      dsimp only [SafeFwdPair] at hsafe
      rw [u_sc,u_f,u_p01,u_z,u_pz,u_pd,u_s5,u_st,u_cl,u_ms] at hsafe
      rcases hsafe with ⟨hst1,hs51,hf2,hp010,hz0,_,hlt_ms⟩ | ⟨hhit,hbody⟩
      · subst hst1;subst hs51;subst hf2;subst hp010;subst hz0
        have hcl0:curLen=0:=(hinv.hst1 rfl).2.2
        have hdfa:=(hinv.hs5_1 rfl rfl).2.2.1 hcl0
        exact False.elim (dfa_prune_contra hinv.hyP hinv.hUP hdfa hlt_ms (fwdChain_to_locChain (fun h=>by omega) hfc))
      · cases hfc with
        | done h56 _ =>
          have hih:=hhit ⟨rfl,rfl,h56⟩
          rcases exists_hit48_of_inHits48 hih with ⟨hr,hmem,_,hsc,_,hch,hhi⟩
          refine ⟨hr,hmem,by simpa [piecesEndSc] using hsc,
            by simpa [piecesDefSum,hhi] using hinv.hhistDef,
            by simpa [hch] using hinv.hcurV,by simpa [hhi] using hinv.hhistV⟩
        | @step0 _ _ _ _ _ ek P rest _ hek hP hnew hpw hs5 hf1 hz5 hnext =>
          have hrm:Nat.land (fwdRuleMask sc20 f 0 zrun 1) (Nat.shiftLeft 1 0)≠0:=
            fwdRuleMask_bit_set (by omega) (by omega) (by omega) (fun _=>⟨rfl,rfl,hf1,hz5⟩) (fun h=>by omega)
          have hm42_bit:=slowFwdM42_bit_set hinv.hpz hinv.hpd hinv.hs5 (by omega) (by omega) hek (by omega)
            (fun h=>⟨(hinv.hst1 h).1,(hinv.hst1 h).2.1⟩) (fun h1 h2=>⟨(hinv.hs5_1 h1 h2).1,(hinv.hs5_1 h1 h2).2.1⟩)
            (fun _ hz1=>hs5 hz1) hinv.hyP hinv.hUP (by simpa using hP)
            (FwdChain.step0 hinv.h128 hek hP hnew hpw hs5 hf1 hz5 hnext) hrm
          have hstep_slow:SafeFwdSlowStep (SafeFwdPair fuel).1 (SafeFwdPair fuel).2
              sst yEnc curY0 curHist hist ek (seam8 yEnc ek) 0 →
              ∃ hr∈hits48All,
                hr.sc20=piecesEndSc sc20 (P::rest) ∧
                histDefSum hr.hist=dAcc+piecesDefSum (P::rest) ∧
                HistValid hr.curHist (U++(P::rest).flatten) ∧
                HistValid hr.hist (U++(P::rest).flatten):=by
            intro hss
            clear hbody hm42_bit hrm hhit
            unfold SafeFwdSlowStep at hss
            rw [u_sc,u_z,u_pz,u_pd,u_s5,u_cl,u_e19] at hss
            simp only [↓reduceIte] at hss
            have hpW:=permW_seam8W hinv.hyP ek
            have hP_perm:∀ w∈P,PermW 8 w:=by
              intro w hw;rw [hP] at hw;rcases List.mem_map.mp hw with ⟨j,hj,rfl⟩
              exact permW_pieceBlkW hpW (List.mem_range.mp hj)
            have hU':∀ u∈U++P,PermW 8 u:=fun u hu=>by
              rcases List.mem_append.mp hu with h | h;exact hinv.hUP u h;exact hP_perm u h
            have hpe:seam8 yEnc ek=enc8 (seam8W y ek):=by rw [hinv.hyEnc,seam8_enc8 hinv.hyP ek]
            have hyExit:excBlk6 (seam8 yEnc ek)=enc8 ((pieceBlkW (seam8W y ek) 6).rotate 7):=by
              have h1:=excBlk_of_deficit hpW (by omega:0<=6)
              rw [←hpe] at h1;exact h1.symm
            have hcurE_lt:=packSlowEnt_lt hpW (lim:=7) (by omega)
            have hcurE_V:EntValid (packSlowEnt (enc8 (seam8W y ek)) 7 (inv32 (unseam5 (enc8 (seam8W y ek))))) (U++P):=
              packSlowEnt_valid hpW (by omega) (fun hb hhb=>List.mem_append_right _ (hP▸List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩))
            have hnCurH_V:HistValid (pushHist (packSlowEnt (seam8 yEnc ek) 7 (inv32 (unseam5 (seam8 yEnc ek)))) curHist) (U++P):=by
              rw [hpe];exact histValid_pushHist hcurE_lt hcurE_V (histValid_mono hinv.hcurV (fun u hu=>List.mem_append_left _ hu))
            have hnCurH_lt:pushHist (packSlowEnt (seam8 yEnc ek) 7 (inv32 (unseam5 (seam8 yEnc ek)))) curHist<2^((curLen+1)*64):=by
              rw [hpe];unfold pushHist;rw [lor_shiftLeft_add0 hcurE_lt]
              have hpow:2^((curLen+1)*64)=2^(curLen*64)*2^64:=by rw [←Nat.pow_add];congr 1;omega
              rw [hpow]
              calc curHist*2^64+packSlowEnt (enc8 (seam8W y ek)) 7 (inv32 (unseam5 (enc8 (seam8W y ek))))
                  < curHist*2^64+2^64:=Nat.add_lt_add_left hcurE_lt _
                _=(curHist+1)*2^64:=by omega
                _<=2^(curLen*64)*2^64:=Nat.mul_le_mul_right _ hinv.hclLt
            have hnCurH_def:histDefSum (pushHist (packSlowEnt (seam8 yEnc ek) 7 (inv32 (unseam5 (seam8 yEnc ek)))) curHist)=0:=by
              rw [hpe,histDefSum_pushHist hcurE_lt,slotDef_packSlowEnt hpW (by omega),hinv.hcurDef]
            have hns5_le:(bif Nat.beq s5z 1&&Nat.beq ek 5 then 1 else 0)<=1:=by
              cases (Nat.beq s5z 1&&Nat.beq ek 5)<;>simp
            have hcl_eq:curLen=zrun:=(hinv.hst1 rfl).2.2
            have hnsc128:sc20+4<128:=fwdChain_sc20_lt hnext
            have hinv':FwdSlowInv
                (packSlowSt (Nat.add sc20 4) 0 0 0 (Nat.add zrun 1) pz pd
                  (bif Nat.beq s5z 1&&Nat.beq ek 5 then 1 else 0) 1 (Nat.add curLen 1) e19)
                (excBlk6 (seam8 yEnc ek)) (bif Nat.beq curLen 0 then yEnc else curY0)
                (pushHist (packSlowEnt (seam8 yEnc ek) 7 (inv32 (unseam5 (seam8 yEnc ek)))) curHist) hist
                (sc20+4) 0 0 (zrun+1) pz pd (bif Nat.beq s5z 1&&Nat.beq ek 5 then 1 else 0) 1 (curLen+1) e19 dAcc
                ((pieceBlkW (seam8W y ek) 6).rotate 7) (U++P):=by
              refine ⟨rfl,hyExit,(permW_pieceBlkW hpW (by omega)).rotate 7,hU',by have:=hinv.h8;omega,hnsc128,
                by omega,by omega,by omega,hinv.hpz,hinv.hpd,hns5_le,by omega,by omega,hnCurH_lt,
                hnCurH_V,histValid_mono hinv.hhistV (fun u hu=>List.mem_append_left _ hu),
                hnCurH_def,hinv.hhistDef,fun h=>by omega,
                fun _=>⟨fun h=>by omega,fun _=>⟨rfl,rfl⟩,by omega⟩,?_⟩
              intro _ hns5
              have hs5_ek:s5z=1/\ek=5:=by
                cases hb:(Nat.beq s5z 1&&Nat.beq ek 5)
                · rw [hb] at hns5;cases hns5
                · simp only [Bool.and_eq_true] at hb;exact ⟨Nat.eq_of_beq_eq_true hb.1,Nat.eq_of_beq_eq_true hb.2⟩
              rcases hs5_ek with ⟨rfl,rfl⟩
              have ⟨hpd1,hseed_old,hdfa0,hdfa_pos⟩:=hinv.hs5_1 rfl rfl
              have hP5:P=pieceWords (seam5W y) 7:=hP
              refine ⟨hpd1,?_,fun h=>by omega,fun _=>?_⟩
              · rw [hP5];exact seedMatch_stepZ hinv.hyP hinv.hUP hseed_old (by rwa [←hP5]) (by rwa [←hP5])
              · by_cases hcl0:curLen=0
                · subst hcl0
                  refine ⟨y,hinv.hyP,by simpa using hinv.hyEnc,rfl,
                    fun w hw=>List.mem_append_right _ (by simpa [zeroChainWords,stepZPowW,hP5] using hw),
                    by simpa [zeroChainWords,stepZPowW,hP5] using hpw,
                    dfaInv_mono (hdfa0 rfl) (fun u hu=>List.mem_append_left _ hu)⟩
                · rcases hdfa_pos (by omega) with ⟨y0,hy0,hcy0,rfl,hzc_sub,hzc_pw,hdfa_y0⟩
                  have hzc_succ:zeroChainWords y0 (curLen+1)=zeroChainWords y0 curLen++P:=by
                    unfold zeroChainWords;rw [List.range_succ,List.map_append,List.map_singleton,List.flatten_append,List.flatten_singleton,hP];rfl
                  have hstep1:(pieceBlkW (seam8W (stepZPowW curLen y0) 5) 6).rotate 7=stepZPowW (curLen+1) y0:=by
                    have:∀ n (w:List ℕ),stepZ1W (stepZPowW n w)=stepZPowW (n+1) w:=fun n=>by
                      induction n with | zero=>intro w;rfl | succ n' ihn=>intro w;exact ihn (stepZ1W w)
                    exact this curLen y0
                  refine ⟨y0,hy0,by rw [beq_false_ne hcl0];exact hcy0,hstep1,?_,?_,
                    dfaInv_mono hdfa_y0 (fun u hu=>List.mem_append_left _ hu)⟩
                  · rw [hzc_succ];intro w hw
                    rcases List.mem_append.mp hw with h | h;exact List.mem_append_left _ (hzc_sub w h);exact List.mem_append_right _ h
                  · rw [hzc_succ,List.pairwise_append]
                    exact ⟨hzc_pw,hpw,fun a ha b hb=>hnew b hb a (hzc_sub a ha)⟩
            have hres:=ihS hinv' hnext hss
            rcases hres with ⟨hr,hmem,hsc_r,hdef_r,hcv_r,hhv_r⟩
            have hPlen:P.length=7:=by rw [hP,pieceWords_length]
            refine ⟨hr,hmem,?_,?_,?_,?_⟩
            · simpa [piecesEndSc,hPlen] using hsc_r
            · simpa [piecesDefSum,hPlen] using hdef_r
            · simpa [List.flatten_cons,List.append_assoc] using hcv_r
            · simpa [List.flatten_cons,List.append_assoc] using hhv_r
          have hfrom_ek:∀ wm,Nat.land wm (Nat.shiftLeft 1 0)≠0 →
              SafeFwdSlowEk (SafeFwdPair fuel).1 (SafeFwdPair fuel).2 sst yEnc curY0 curHist hist ek wm →
              SafeFwdSlowStep (SafeFwdPair fuel).1 (SafeFwdPair fuel).2 sst yEnc curY0 curHist hist ek (seam8 yEnc ek) 0:=by
            intro wm hwb hek_safe
            rcases hek_safe with hw0 | hno | ⟨md,sCol,hcol,hsurv⟩
            · rw [hw0] at hwb;exact False.elim (hwb (Nat.zero_and _))
            · exact hno 0 (by omega) hwb
            · rw [u_cl] at hcol
              have hpe:seam8 yEnc ek=enc8 (seam8W y ek):=by rw [hinv.hyEnc,seam8_enc8 hinv.hyP ek]
              rw [hpe] at hcol
              have hpW:=permW_seam8W hinv.hyP ek
              have hsCol_lt:sCol<7:=by
                rcases hcol.2 with hc0 | ⟨_,_,_,_,_,hs,_⟩
                · rcases getSlowSlot_valid hinv.hcurV hinv.hhistV (entCollSlow_anc_ne_zero hcol) with ⟨u0,hu0,hinv0,_⟩
                  rw [←hinv0,unseam5_enc8 hpW] at hc0
                  exact False.elim (compose21_ne_zero hu0 (permW_unseam5W hpW) hc0)
                · exact hs
              exfalso
              exact entCollSlow_contra hpW
                (getSlowSlot_valid hinv.hcurV hinv.hhistV (entCollSlow_anc_ne_zero hcol)) hinv.hUP hcol
                (by omega:0<=6) (by omega)
                (fun s hs u hu=>hnew _ (hP▸List.mem_map.mpr ⟨s,List.mem_range.mpr (by omega),rfl⟩) u hu)
          split_ifs at hbody with hhyb
          · rcases hbody with ⟨hbody_s,hbody_f⟩
            by_cases hek5:ek=5
            · subst hek5
              simp only [Bool.and_eq_true] at hhyb
              have hs51:s5z=1:=Nat.eq_of_beq_eq_true hhyb.1.1.1.1.1.1.1.1.2
              have hf2:f=2:=Nat.eq_of_beq_eq_true hhyb.1.1.1.1.1.1.1.2
              have hz0:zrun=0:=Nat.eq_of_beq_eq_true hhyb.1.1.1.1.1.2
              have hcl0:curLen=0:=Nat.eq_of_beq_eq_true hhyb.1.1.1.1.2
              have hpd1:1<=pd:=Nat.le_of_ble_eq_true hhyb.1.1.1.2
              have hsc_lt:sc20<fastZ1Max (Nat.add (Nat.mul 6 (sel(Nat.ble pz 4,pz,4))) (Nat.sub pd 1)):=
                Nat.le_of_ble_eq_true hhyb.1.2
              have hpzC:sel(Nat.ble pz 4,pz,4)=pz:=by rw [N8Line1Local.cond_rec,Nat.ble_eq.mpr hinv.hpz];rfl
              rw [hpzC] at hsc_lt hbody_f
              have hidx_eq:Nat.add (Nat.mul 6 pz) (Nat.sub pd 1)=pz*6+(pd - 1):=by
                simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq];omega
              rw [hidx_eq] at hsc_lt hbody_f
              rw [u_e19] at hbody_f
              subst hs51;subst hf2;subst hz0;subst hcl0
              have hfz32:=fastZ1Max_le_32 (show pz*6+(pd - 1)<30 by have:=hinv.hpz;have:=hinv.hpd;omega)
              exact ihF rfl hinv.hyEnc hinv.hyP hinv.hUP hinv.hpz hpd1 hinv.hpd (by omega)
                hinv.hhistV hinv.hhistDef (hinv.hs5_1 rfl rfl).2.1 ((hinv.hs5_1 rfl rfl).2.2.1 rfl)
                (Or.inr ⟨hinv.h8,hsc_lt,P,rest,rfl,hP⟩)
                (FwdChain.step0 hinv.h128 (by omega) hP hnew hpw hs5 hf1 hz5 hnext) hbody_f
            · exact hstep_slow (hfrom_ek _ (hyb_mask_extract hek (by omega) (fun h=>hek5 h.1) hm42_bit) (hbody_s ek hek))
          · exact hstep_slow (hfrom_ek _ hm42_bit (hbody ek hek))
        | @stepPos _ _ _ _ _ _ _ ek d P rest _ hek hd1 hd6 hP hnew hpw hst0c hst1c hnext =>
          have hrm:Nat.land (fwdRuleMask sc20 f p01 zrun started) (Nat.shiftLeft 1 d)≠0:=
            fwdRuleMask_bit_set hinv.hst hinv.hp01 hd6 (fun h=>by omega) (fun _=>⟨hst0c,hst1c⟩)
          have hm42_bit:=slowFwdM42_bit_set hinv.hpz hinv.hpd hinv.hs5 hinv.hst hinv.hp01 hek hd6
            (fun h=>⟨(hinv.hst1 h).1,(hinv.hst1 h).2.1⟩) (fun h1 h2=>⟨(hinv.hs5_1 h1 h2).1,(hinv.hs5_1 h1 h2).2.1⟩)
            (fun h=>by omega) hinv.hyP hinv.hUP hP
            (FwdChain.stepPos hinv.h128 hek hd1 hd6 hP hnew hpw hst0c hst1c hnext) hrm
          have hstep_slow:SafeFwdSlowStep (SafeFwdPair fuel).1 (SafeFwdPair fuel).2
              sst yEnc curY0 curHist hist ek (seam8 yEnc ek) d →
              ∃ hr∈hits48All,
                hr.sc20=piecesEndSc sc20 (P::rest) ∧
                histDefSum hr.hist=dAcc+piecesDefSum (P::rest) ∧
                HistValid hr.curHist (U++(P::rest).flatten) ∧
                HistValid hr.hist (U++(P::rest).flatten):=by
            intro hss
            clear hbody hm42_bit hrm hhit
            have hpW:=permW_seam8W hinv.hyP ek
            have hP_perm:∀ w∈P,PermW 8 w:=by
              intro w hw;rw [hP] at hw;rcases List.mem_map.mp hw with ⟨j,hj,rfl⟩
              exact permW_pieceBlkW hpW (by have:=List.mem_range.mp hj;omega)
            have hU':∀ u∈U++P,PermW 8 u:=fun u hu=>by
              rcases List.mem_append.mp hu with h | h;exact hinv.hUP u h;exact hP_perm u h
            have hpe:seam8 yEnc ek=enc8 (seam8W y ek):=by rw [hinv.hyEnc,seam8_enc8 hinv.hyP ek]
            have hyExit:excBlkPos d (seam8 yEnc ek)=enc8 ((pieceBlkW (seam8W y ek) (6 - d)).rotate 7):=by
              rw [hpe];exact excBlk_pos_eq hpW hd1 hd6
            let isMac:=(Nat.beq curLen 0&&Nat.beq ek 5)||(Nat.blt 0 curLen&&Nat.beq s5z 1&&Nat.beq ek 5)
            let nh:=bif isMac then
              let my0:=bif Nat.beq curLen 0 then yEnc else curY0
              pushHist (packMacroEnt my0 curLen (Nat.add (Nat.sub 6 d) 1) (inv32 my0)) hist
            else
              pushHist (packSlowEnt (seam8 yEnc ek) (Nat.add (Nat.sub 6 d) 1) (inv32 (unseam5 (seam8 yEnc ek))))
                (appendHist curLen curHist hist)
            have hlim_eq:Nat.add (Nat.sub 6 d) 1=7 - d:=by simp only [Nat.add_eq,Nat.sub_eq];omega
            have hnh_V_Def:HistValid nh (U++P)/\histDefSum nh=dAcc+d:=by
              dsimp only [nh];cases hm:isMac with
              | false =>
                dsimp only [Bool.cond_false];rw [hlim_eq,hpe]
                have hse_lt:=packSlowEnt_lt hpW (lim:=7 - d) (by omega)
                have hse_V:EntValid (packSlowEnt (enc8 (seam8W y ek)) (7 - d) (inv32 (unseam5 (enc8 (seam8W y ek))))) (U++P):=
                  packSlowEnt_valid hpW (by omega) (fun hb hhb=>List.mem_append_right _ (hP▸List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩))
                have happ_V:HistValid (appendHist curLen curHist hist) (U++P):=
                  histValid_appendHist hinv.hclLt
                    (histValid_mono hinv.hcurV (fun u hu=>List.mem_append_left P hu))
                    (histValid_mono hinv.hhistV (fun u hu=>List.mem_append_left P hu))
                refine ⟨histValid_pushHist hse_lt hse_V happ_V,?_⟩
                rw [histDefSum_pushHist hse_lt,slotDef_packSlowEnt hpW (by omega),
                    histDefSum_appendHist curLen curHist hist hinv.hclLt,hinv.hcurDef,hinv.hhistDef]
                omega
              | true =>
                dsimp only [Bool.cond_true];rw [hlim_eq]
                dsimp only [isMac] at hm;simp only [Bool.or_eq_true,Bool.and_eq_true] at hm
                rcases hm with ⟨hcl0,hek5⟩ | ⟨⟨hclp,hs51⟩,hek5⟩
                · rw [hcl0];dsimp only [Bool.cond_true]
                  have hcl0':=Nat.eq_of_beq_eq_true hcl0
                  have hek5':=Nat.eq_of_beq_eq_true hek5
                  subst hcl0';subst hek5';rw [hinv.hyEnc]
                  have hme_lt:=packMacroEnt_lt hinv.hyP (zLim:=0) (limLast:=7 - d) (by omega) (by omega)
                  have hme_V:EntValid (packMacroEnt (enc8 y) 0 (7 - d) (inv32 (enc8 y))) (U++P):=
                    packMacroEnt_valid hinv.hyP (by omega) (by omega) (fun h hb hh hhb=>by
                      have hh0:h=0:=by omega
                      subst hh0;simp only [Nat.lt_irrefl,↓reduceIte] at hhb
                      exact List.mem_append_right _ (hP▸List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩))
                  refine ⟨histValid_pushHist hme_lt hme_V (histValid_mono hinv.hhistV (fun u hu=>List.mem_append_left _ hu)),?_⟩
                  rw [histDefSum_pushHist hme_lt,slotDef_packMacroEnt hinv.hyP (by omega) (by omega) (by omega),hinv.hhistDef]
                  omega
                · have hclp':0<curLen:=Nat.le_of_ble_eq_true hclp
                  have hs51':s5z=1:=Nat.eq_of_beq_eq_true hs51
                  have hek5':ek=5:=Nat.eq_of_beq_eq_true hek5
                  subst hs51';subst hek5'
                  have hst1:started=1:=by
                    by_contra hne;have:=(hinv.hst0 (by have:=hinv.hst;omega)).2.2.2.1;omega
                  subst hst1
                  rcases (hinv.hs5_1 rfl rfl).2.2.2 hclp' with ⟨y0,hy0,hcy0,hy_eq,hzc_sub,_,_⟩
                  rw [beq_false_ne (by omega:curLen≠0)];dsimp only [Bool.cond_false]
                  rw [hcy0]
                  have hme_lt:=packMacroEnt_lt hy0 hinv.hcl (by omega:7 - d<=7)
                  have hme_V:EntValid (packMacroEnt (enc8 y0) curLen (7 - d) (inv32 (enc8 y0))) (U++P):=
                    packMacroEnt_valid hy0 hinv.hcl (by omega) (fun h hb hh hhb=>by
                      by_cases hlt:h<curLen
                      · simp only [hlt,↓reduceIte] at hhb
                        exact List.mem_append_left _ (hzc_sub _ (List.mem_flatten.mpr
                          ⟨_,List.mem_map.mpr ⟨h,List.mem_range.mpr hlt,rfl⟩,List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩⟩))
                      · have heq:h=curLen:=by omega
                        subst heq;simp only [Nat.lt_irrefl,↓reduceIte] at hhb
                        exact List.mem_append_right _ (hP▸hy_eq▸List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩))
                  refine ⟨histValid_pushHist hme_lt hme_V (histValid_mono hinv.hhistV (fun u hu=>List.mem_append_left _ hu)),?_⟩
                  rw [histDefSum_pushHist hme_lt,slotDef_packMacroEnt hy0 hinv.hcl (by omega) (by omega),hinv.hhistDef]
                  omega
            let nsc:=Nat.sub (Nat.add sc20 4) (Nat.mul 9 d)
            let nf:=bif (Nat.beq started 0||Nat.beq f 0) then (bif Nat.ble 2 d then 2 else 1) else (bif Nat.ble 2 d then 2 else f)
            let np01:=bif ((Nat.beq started 0||Nat.beq f 0)&&Nat.beq d 1) then 1 else 0
            let npz:=bif (Nat.beq f 0&&Nat.beq ek 5&&(Nat.beq s5z 1||Nat.beq started 0)) then zrun else 0
            let pz2:=bif Nat.ble npz 4 then npz else 4
            let nidx:=Nat.add (Nat.mul 6 pz2) (Nat.sub d 1)
            let ne19:=bif (isMac&&Nat.ble 1 curLen&&Nat.ble curLen 4&&(Nat.beq d 2||Nat.beq d 3)) then
              dfaStep (Nat.lor (Nat.shiftLeft (Nat.sub curLen 1) 1) (Nat.sub d 2)) (Nat.land e19 16383) else 0
            have hnsc_ge8:8<=nsc:=by
              have hd_c:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
              by_cases hst0:started=0
              · have hb:=hst0c hst0
                rcases hd_c with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (dsimp only [nsc];simp only [Nat.add_eq,Nat.sub_eq,Nat.mul_eq];split_ifs at hb<;>omega)
              · have hb:=(hst1c (by have:=hinv.hst;omega)).2.2
                rcases hd_c with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (dsimp only [nsc];simp only [Nat.add_eq,Nat.sub_eq,Nat.mul_eq];split_ifs at hb<;>omega)
            have hnf_eq:nf=(if started=0\/f=0 then (if 2<=d then 2 else 1) else (if 2<=d then 2 else f)):=by
              dsimp only [nf]
              by_cases h1:started=0\/f=0
              · have hb:(Nat.beq started 0||Nat.beq f 0)=true:=by
                  rcases h1 with rfl | rfl<;>simp
                rw [hb];simp only [h1,↓reduceIte,Bool.cond_true]
                by_cases h2:2<=d
                · rw [Nat.ble_eq.mpr h2];simp [h2]
                · rw [ble_eq_false_of_lt (by omega)];simp [h2]
              · have hb:(Nat.beq started 0||Nat.beq f 0)=false:=by
                  rw [beq_false_ne (fun h=>h1 (Or.inl h)),beq_false_ne (fun h=>h1 (Or.inr h))];rfl
                rw [hb];simp only [h1,↓reduceIte,Bool.cond_false]
                by_cases h2:2<=d
                · rw [Nat.ble_eq.mpr h2];simp [h2]
                · rw [ble_eq_false_of_lt (by omega)];simp [h2]
            have hnp01_eq:np01=(if (started=0\/f=0)/\d=1 then 1 else 0):=by
              dsimp only [np01]
              by_cases h1:(started=0\/f=0)/\d=1
              · have hb:((Nat.beq started 0||Nat.beq f 0)&&Nat.beq d 1)=true:=by
                  rw [Bool.and_eq_true,h1.2,Nat.beq_refl];refine ⟨?_,rfl⟩
                  rcases h1.1 with rfl | rfl<;>simp
                rw [hb];simp [h1]
              · have hb:((Nat.beq started 0||Nat.beq f 0)&&Nat.beq d 1)=false:=by
                  by_cases hd1e:d=1
                  · have hno:¬ (started=0\/f=0):=fun h=>h1 ⟨h,hd1e⟩
                    rw [beq_false_ne (fun h=>hno (Or.inl h)),beq_false_ne (fun h=>hno (Or.inr h))];rfl
                  · rw [beq_false_ne hd1e,Bool.and_false]
                rw [hb];simp [h1]
            have hpz2_le:pz2<=4:=by
              dsimp only [pz2];cases h:Nat.ble npz 4
              · exact Nat.le_refl 4
              · exact Nat.le_of_ble_eq_true h
            have hseed':SeedMatch pz2 d 0 ((pieceBlkW (seam8W y ek) (6 - d)).rotate 7) (U++P):=by
              by_cases hcond:f=0/\ek=5/\(s5z=1\/started=0)
              · rcases hcond with ⟨rfl,rfl,hs_or⟩
                have hnpz_eq:npz=zrun:=by
                  dsimp only [npz];rw [Nat.beq_refl,Nat.beq_refl]
                  have hb:(Nat.beq s5z 1||Nat.beq started 0)=true:=by
                    rcases hs_or with rfl | rfl<;>simp
                  rw [hb];rfl
                have hP5:P=pieceWords (seam5W y) (7 - d):=hP
                by_cases hst0:started=0
                · rcases hinv.hst0 hst0 with ⟨_,_,hz2,_,_,_,yInit,hyInit,hy_eq,hzc_sub,hzc_pw⟩
                  have hpz2_2:pz2=2:=by dsimp only [pz2];rw [hnpz_eq,hz2];rfl
                  rw [hpz2_2,hy_eq]
                  have hmw_sub:∀ w∈macroWords yInit 2 d,w∈U++P:=by
                    intro w hw;rcases List.mem_append.mp hw with h | h
                    · exact List.mem_append_left _ (hzc_sub w h)
                    · exact List.mem_append_right _ (hP5▸hy_eq▸h)
                  have hmw_pw:List.Pairwise (fun a b=>¬ a ~r b) (macroWords yInit 2 d):=by
                    unfold macroWords;rw [List.pairwise_append]
                    exact ⟨hzc_pw,by rw [←hy_eq,← hP5];exact hpw,
                      fun a ha b hb=>hnew b (by rw [hP5,hy_eq];exact hb) a (hzc_sub a ha)⟩
                  exact seedMatch_of_macro (by omega) (by omega) hd1 hd6 hyInit hmw_sub hmw_pw
                · have hst1:started=1:=by have:=hinv.hst;omega
                  have hs51:s5z=1:=by rcases hs_or with h | h;exact h;omega
                  subst hst1;subst hs51
                  have hcl_eq:curLen=zrun:=(hinv.hst1 rfl).2.2
                  have hzpos:1<=zrun:=by
                    by_contra h0;have hz0:zrun=0:=by omega
                    rcases (hinv.hst1 rfl).1 hz0 with ⟨h2,_⟩ | ⟨h1,_⟩<;>omega
                  rcases (hinv.hs5_1 rfl rfl).2.2.2 (by omega) with ⟨y0,hy0,_,hy_eq,hzc_sub,hzc_pw,_⟩
                  by_cases hz4:zrun<=4
                  · have hpz2_eq:pz2=zrun:=by dsimp only [pz2];rw [hnpz_eq,Nat.ble_eq.mpr hz4];rfl
                    rw [hpz2_eq,hy_eq,hcl_eq]
                    have hmw_sub:∀ w∈macroWords y0 zrun d,w∈U++P:=by
                      intro w hw;rcases List.mem_append.mp hw with h | h
                      · exact List.mem_append_left _ (hzc_sub w (hcl_eq▸h))
                      · exact List.mem_append_right _ (hP5▸hy_eq▸hcl_eq▸h)
                    have hmw_pw:List.Pairwise (fun a b=>¬ a ~r b) (macroWords y0 zrun d):=by
                      unfold macroWords;rw [List.pairwise_append]
                      exact ⟨hcl_eq▸hzc_pw,by rw [←hcl_eq,← hy_eq,← hP5];exact hpw,
                        fun a ha b hb=>hnew b (by rw [hP5,hy_eq,hcl_eq];exact hb) a (hzc_sub a (hcl_eq▸ha))⟩
                    exact seedMatch_of_macro hzpos hz4 hd1 hd6 hy0 hmw_sub hmw_pw
                  · have hz5:zrun=5:=by have:=hinv.hz;omega
                    have hpz2_4:pz2=4:=by dsimp only [pz2];rw [hnpz_eq,hz5];rfl
                    rw [hpz2_4,hy_eq,hcl_eq,hz5]
                    have hstep4:stepZPowW 5 y0=stepZPowW 4 (stepZ1W y0):=rfl
                    rw [hstep4]
                    have hmw_sub:∀ w∈macroWords (stepZ1W y0) 4 d,w∈U++P:=by
                      intro w hw;rcases List.mem_append.mp hw with h | h
                      · exact List.mem_append_left _ (hzc_sub w (by rw [hcl_eq,hz5];exact zeroChainWords_tail4 hy0 w h))
                      · exact List.mem_append_right _ (by rw [hP5,hy_eq,hcl_eq,hz5];exact h)
                    have hmw_pw:List.Pairwise (fun a b=>¬ a ~r b) (macroWords (stepZ1W y0) 4 d):=by
                      unfold macroWords;rw [List.pairwise_append]
                      exact ⟨zeroChainWords_tail4_pw (by rw [←hz5,← hcl_eq];exact hzc_pw),
                        by rw [←hstep4,← hz5,← hcl_eq,← hy_eq,← hP5];exact hpw,
                        fun a ha b hb=>hnew b (by rw [hP5,hy_eq,hcl_eq,hz5];exact hb) a
                          (hzc_sub a (by rw [hcl_eq,hz5];exact zeroChainWords_tail4 hy0 a ha))⟩
                    exact seedMatch_of_macro (by omega) (by omega) hd1 hd6 (permW_stepZ1W hy0) hmw_sub hmw_pw
              · have hnpz0:npz=0:=by
                  dsimp only [npz]
                  have hb:(Nat.beq f 0&&Nat.beq ek 5&&(Nat.beq s5z 1||Nat.beq started 0))=false:=by
                    cases h:(Nat.beq f 0&&Nat.beq ek 5&&(Nat.beq s5z 1||Nat.beq started 0)) with
                    | false=>rfl
                    | true =>
                      simp only [Bool.and_eq_true,Bool.or_eq_true] at h
                      exact False.elim (hcond ⟨Nat.eq_of_beq_eq_true h.1.1,Nat.eq_of_beq_eq_true h.1.2,
                        h.2.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true⟩)
                  rw [hb];rfl
                have hpz2_0:pz2=0:=by dsimp only [pz2];rw [hnpz0];rfl
                rw [hpz2_0]
                exact seedMatch_zero hd1 hd6 hpW (fun w hw=>List.mem_append_right _ (hP▸hw)) (hP▸hpw)
            have hdfa':DfaInv ne19 ((pieceBlkW (seam8W y ek) (6 - d)).rotate 7) (U++P):=by
              clear hss
              dsimp only [ne19]
              cases hcd:(isMac&&Nat.ble 1 curLen&&Nat.ble curLen 4&&(Nat.beq d 2||Nat.beq d 3)) with
              | false=>exact dfaInv_zero _ _
              | true =>
                dsimp only [Bool.cond_true]
                simp only [Bool.and_eq_true,Bool.or_eq_true] at hcd
                have hcl1:1<=curLen:=Nat.le_of_ble_eq_true hcd.1.1.2
                have hcl4:curLen<=4:=Nat.le_of_ble_eq_true hcd.1.2
                have hd23:d=2\/d=3:=hcd.2.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true
                have hisMac:=hcd.1.1.1
                dsimp only [isMac] at hisMac;simp only [Bool.or_eq_true,Bool.and_eq_true] at hisMac
                have hs5_ek:s5z=1/\ek=5:=by
                  rcases hisMac with ⟨hcl0,_⟩ | ⟨⟨_,hs51⟩,hek5⟩
                  · have:=Nat.eq_of_beq_eq_true hcl0;omega
                  · exact ⟨Nat.eq_of_beq_eq_true hs51,Nat.eq_of_beq_eq_true hek5⟩
                rcases hs5_ek with ⟨rfl,rfl⟩
                have hst1:started=1:=by
                  by_contra hne;have:=(hinv.hst0 (by have:=hinv.hst;omega)).2.2.2.1;omega
                subst hst1
                have hP5:P=pieceWords (seam5W y) (7 - d):=hP
                rcases (hinv.hs5_1 rfl rfl).2.2.2 (by omega) with ⟨y0,hy0,_,hy_eq,hzc_sub,hzc_pw,hdfa_y0⟩
                have hsym_props:∀ c k,1 ≤ c->c ≤ 4->(k=2\/k=3) →
                    let a:=Nat.lor (Nat.shiftLeft (Nat.sub c 1) 1) (Nat.sub k 2)
                    a<8/\a / 2+1=c/\a%2+2=k:=fun c k hc1 hc4 hk=>by
                  intro a
                  have ha_eq:a=(c - 1)*2+(k - 2):=by
                    dsimp only [a];rw [lor_shiftLeft_add0 (k:=1) (by simp only [Nat.sub_eq];omega)];simp only [Nat.sub_eq];omega
                  rw [ha_eq];omega
                have ⟨ha8,haz,had⟩:=hsym_props curLen d hcl1 hcl4 hd23
                refine dfaInv_step ha8 hy0 hdfa_y0 ?_ (fun u hu=>List.mem_append_left _ hu) ?_ ?_
                · rw [haz,had,hy_eq];rfl
                · rw [haz,had];intro w hw;rcases List.mem_append.mp hw with h | h
                  · exact List.mem_append_left _ (hzc_sub w h)
                  · exact List.mem_append_right _ (hP5▸hy_eq▸h)
                · rw [haz,had];unfold macroWords;rw [List.pairwise_append]
                  exact ⟨hzc_pw,by rw [←hy_eq,← hP5];exact hpw,
                    fun u hu v hv=>hnew v (by rw [hP5,hy_eq];exact hv) u (hzc_sub u hu)⟩
            have hnext':FwdChain ((pieceBlkW (seam8W y ek) (6 - d)).rotate 7) (U++P) nsc nf np01 0 1 rest:=by
              rw [hnf_eq,hnp01_eq];exact hnext
            have hres:∃ hr∈hits48All,
                hr.sc20=piecesEndSc nsc rest ∧
                histDefSum hr.hist=(dAcc+d)+piecesDefSum rest ∧
                HistValid hr.curHist ((U++P)++rest.flatten) ∧
                HistValid hr.hist ((U++P)++rest.flatten):=by
              unfold SafeFwdSlowStep at hss
              rw [u_sc,u_f,u_z,u_pz,u_pd,u_s5,u_st,u_cl,u_e19] at hss
              simp only [show d≠0 by omega,↓reduceIte] at hss
              change (if (Nat.beq nf 2&&Nat.beq np01 0&&Nat.blt nsc (fastMax nidx))=true then
                  (SafeFwdPair fuel).1 (Nat.lor (Nat.shiftLeft ne19 11) (Nat.lor (Nat.shiftLeft nidx 6) nsc)) (excBlkPos d (seam8 yEnc ek)) nh
                else
                  (SafeFwdPair fuel).2 (packSlowSt nsc 0 nf np01 0 pz2 d 1 1 0 ne19) (excBlkPos d (seam8 yEnc ek)) 0 0 nh) at hss
              by_cases hgo_f:(Nat.beq nf 2&&Nat.beq np01 0&&Nat.blt nsc (fastMax nidx))=true
              · simp only [hgo_f,↓reduceIte] at hss
                simp only [Bool.and_eq_true] at hgo_f
                have hnf2:nf=2:=Nat.eq_of_beq_eq_true hgo_f.1.1
                have hnp0:np01=0:=Nat.eq_of_beq_eq_true hgo_f.1.2
                have hnsc_fm:nsc<fastMax nidx:=Nat.le_of_ble_eq_true hgo_f.2
                have hnidx_eq:nidx=pz2*6+(d - 1):=by dsimp only [nidx];simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq];omega
                rw [hnidx_eq] at hnsc_fm
                have hfm27:=fastMax_le_27 (show pz2*6+(d - 1)<30 by omega)
                rw [hnf2,hnp0] at hnext'
                have hst_eq:Nat.lor (Nat.shiftLeft ne19 11) (Nat.lor (Nat.shiftLeft nidx 6) nsc) =
                    Nat.lor (Nat.shiftLeft ne19 11) (Nat.lor (Nat.shiftLeft (pz2*6+(d - 1)) 6) nsc):=
                  congrArg (fun x=>Nat.lor (Nat.shiftLeft ne19 11) (Nat.lor (Nat.shiftLeft x 6) nsc)) hnidx_eq
                exact ihF hst_eq hyExit ((permW_pieceBlkW hpW (by omega)).rotate 7) hU' hpz2_le hd1 hd6 (by omega)
                  hnh_V_Def.1 hnh_V_Def.2 hseed' hdfa' (Or.inl hnsc_fm) hnext' hss
              · simp only [hgo_f] at hss
                have hnf_le:nf<=2:=by rw [hnf_eq];split_ifs<;>have:=hinv.hf<;>omega
                have hnp01_le:np01<=1:=by rw [hnp01_eq];split_ifs<;>omega
                have hnf_rel:(nf=2/\np01=0)\/(nf=1/\np01=1):=by
                  rw [hnf_eq,hnp01_eq]
                  by_cases h1:started=0\/f=0
                  · simp only [h1,↓reduceIte,true_and]
                    by_cases h2:2<=d
                    · simp [h2,show d≠1 by omega]
                    · have hd1e:d=1:=by omega
                      simp [hd1e]
                  · have hst1:started=1:=by have:=hinv.hst;omega
                    have hfne0:f≠0:=fun h=>h1 (Or.inr h)
                    have hz0:zrun=0:=by
                      by_contra hne;have:=(hinv.hst1 hst1).2.1 (by omega);omega
                    simp only [h1,↓reduceIte,false_and]
                    rcases (hinv.hst1 hst1).1 hz0 with ⟨hf2,_⟩ | ⟨hf1,hp1⟩
                    · subst hf2;left;exact ⟨by split_ifs<;>rfl,trivial⟩
                    · have hd2:2<=d:=(hst1c hst1).1 hp1
                      left;simp [hd2]
                refine ihS ⟨rfl,hyExit,(permW_pieceBlkW hpW (by omega)).rotate 7,hU',hnsc_ge8,
                  fwdChain_sc20_lt hnext',hnf_le,hnp01_le,by omega,hpz2_le,hd6,by omega,by omega,by omega,
                  by decide,histValid_zero _,hnh_V_Def.1,histDefSum_zero,hnh_V_Def.2,fun h=>by omega,
                  fun _=>⟨fun _=>hnf_rel,fun h=>by omega,rfl⟩,
                  fun _ _=>⟨hd1,hseed',fun _=>hdfa',fun h=>by omega⟩⟩ hnext' hss
            rcases hres with ⟨hr,hmem,hsc_r,hdef_r,hcv_r,hhv_r⟩
            have hPlen:P.length=7 - d:=by rw [hP,pieceWords_length]
            refine ⟨hr,hmem,?_,?_,?_,?_⟩
            · simpa [piecesEndSc,hPlen,nsc,show 7 - (7 - d)=d by omega] using hsc_r
            · simpa [piecesDefSum,hPlen,show 7 - (7 - d)=d by omega,Nat.add_assoc] using hdef_r
            · simpa [List.flatten_cons,List.append_assoc] using hcv_r
            · simpa [List.flatten_cons,List.append_assoc] using hhv_r
          have hfrom_ek:∀ wm,Nat.land wm (Nat.shiftLeft 1 d)≠0 →
              SafeFwdSlowEk (SafeFwdPair fuel).1 (SafeFwdPair fuel).2 sst yEnc curY0 curHist hist ek wm →
              SafeFwdSlowStep (SafeFwdPair fuel).1 (SafeFwdPair fuel).2 sst yEnc curY0 curHist hist ek (seam8 yEnc ek) d:=by
            intro wm hwb hek_safe
            rcases hek_safe with hw0 | hno | ⟨md,sCol,hcol,hsurv⟩
            · rw [hw0] at hwb;exact False.elim (hwb (Nat.zero_and _))
            · exact hno d hd6 hwb
            · rw [u_cl] at hcol
              have hpe:seam8 yEnc ek=enc8 (seam8W y ek):=by rw [hinv.hyEnc,seam8_enc8 hinv.hyP ek]
              rw [hpe] at hcol
              have hpW:=permW_seam8W hinv.hyP ek
              have hsCol_lt:sCol<7:=by
                rcases hcol.2 with hc0 | ⟨_,_,_,_,_,hs,_⟩
                · rcases getSlowSlot_valid hinv.hcurV hinv.hhistV (entCollSlow_anc_ne_zero hcol) with ⟨u0,hu0,hinv0,_⟩
                  rw [←hinv0,unseam5_enc8 hpW] at hc0
                  exact False.elim (compose21_ne_zero hu0 (permW_unseam5W hpW) hc0)
                · exact hs
              by_cases hlt:sCol<7 - d
              · exfalso
                exact entCollSlow_contra hpW
                  (getSlowSlot_valid hinv.hcurV hinv.hhistV (entCollSlow_anc_ne_zero hcol)) hinv.hUP hcol
                  hd6 hlt
                  (fun s hs u hu=>hnew _ (hP▸List.mem_map.mpr ⟨s,List.mem_range.mpr (by omega),rfl⟩) u hu)
              · refine hsurv d hd6 ?_
                rw [bit_test_ne_zero] at hwb ⊢
                change (wm &&& _).testBit d=true
                rw [Nat.testBit_and,hwb,sCol_mask_bit_set hsCol_lt hd6 (by omega)];rfl
          split_ifs at hbody with hhyb
          · rcases hbody with ⟨hbody_s,_⟩
            exact hstep_slow (hfrom_ek _ (hyb_mask_extract hek hd6 (fun h=>by omega) hm42_bit) (hbody_s ek hek))
          · exact hstep_slow (hfrom_ek _ hm42_bit (hbody ek hek))⟩
def yInit02:List ℕ:=[8,7,6,1,2,3,4,5]
theorem root02_init_eqs :
    PermW 8 yInit02 ∧
    seam5W yInit02=List.range' 1 8 ∧
    enc8 (stepZPowW 2 yInit02)=yRoot02 ∧
    packMacroEnt (enc8 yInit02) 1 7 (inv32 (enc8 yInit02))=rootEnt02:=by
  refine ⟨⟨by decide,rfl,fun a=>by
      change a∈[8,7,6,1,2,3,4,5]<->1<=a/\a<=8
      simp only [List.mem_cons,List.not_mem_nil,or_false];omega⟩,
    rfl,by decide,by decide⟩
theorem root02_hit {Ps:List (List (List ℕ))}
    (hpw02:List.Pairwise (fun a b=>¬ a ~r b) (zeroChainWords yInit02 2))
    (hfc:FwdChain (stepZPowW 2 yInit02) (zeroChainWords yInit02 2) 28 0 0 2 0 Ps) :
    ∃ hr∈hits48All,
      hr.sc20=piecesEndSc 28 Ps ∧
      histDefSum hr.hist=piecesDefSum Ps ∧
      HistValid hr.curHist (zeroChainWords yInit02 2++Ps.flatten) ∧
      HistValid hr.hist (zeroChainWords yInit02 2++Ps.flatten):=by
  have ⟨hy0P,_,hyRoot,hEnt⟩:=root02_init_eqs
  have hU0:∀ u∈zeroChainWords yInit02 2,PermW 8 u:=by
    intro u hu;rcases List.mem_flatten.mp hu with ⟨L,hL,huL⟩
    rcases List.mem_map.mp hL with ⟨j,_,rfl⟩
    rcases List.mem_map.mp huL with ⟨s,hs,rfl⟩
    exact permW_pieceBlkW (permW_seam5W (permW_stepZPowW hy0P j)) (List.mem_range.mp hs)
  have hEntV:EntValid rootEnt02 (zeroChainWords yInit02 2):=by
    rw [←hEnt]
    refine packMacroEnt_valid hy0P (by omega) (by omega) (fun h hb hh hhb=>?_)
    have hlt2:h<2:=by omega
    have hb7:hb<7:=by split at hhb<;>omega
    exact List.mem_flatten.mpr ⟨_,List.mem_map.mpr ⟨h,List.mem_range.mpr hlt2,rfl⟩,
      List.mem_map.mpr ⟨hb,List.mem_range.mpr hb7,rfl⟩⟩
  have hHistV:HistValid rootEnt02 (zeroChainWords yInit02 2):=by
    have hlt64:rootEnt02<2^64:=by decide
    have hpush:pushHist rootEnt02 0=rootEnt02:=by unfold pushHist;simp
    rw [←hpush]
    exact histValid_pushHist hlt64 hEntV (histValid_zero _)
  have hinv:FwdSlowInv (packSlowSt 28 0 0 0 2 0 0 0 0 0 0) yRoot02 0 0 rootEnt02
      28 0 0 2 0 0 0 0 0 0 0 (stepZPowW 2 yInit02) (zeroChainWords yInit02 2):=
    ⟨rfl,hyRoot.symm,permW_stepZPowW hy0P 2,hU0,by omega,by omega,by omega,by omega,
     by omega,by omega,by omega,by omega,by omega,by omega,by decide,
     histValid_zero _,hHistV,histDefSum_zero,histDefSum_rootEnt02,
     fun _=>⟨rfl,rfl,rfl,rfl,rfl,rfl,yInit02,hy0P,rfl,fun _ h=>h,hpw02⟩,
     fun h=>by omega,fun h=>by omega⟩
  simpa using (fwdWalk_hit 560).2 hinv hfc root02_safe
def revBlk (w:List ℕ):List ℕ:=(w.rotate 7).reverse
theorem revBlk_eight (a0 a1 a2 a3 a4 a5 a6 a7:ℕ) :
    revBlk [a0,a1,a2,a3,a4,a5,a6,a7]=[a6,a5,a4,a3,a2,a1,a0,a7]:=rfl
theorem revBlk_length {w:List ℕ} (hw:w.length=8):(revBlk w).length=8:=by
  simp [revBlk,hw]
theorem revBlk_invol {w:List ℕ} (hw:w.length=8):revBlk (revBlk w)=w:=by
  match w,hw with | [_,_,_,_,_,_,_,_],_=>rfl
theorem permW_revBlk {w:List ℕ} (hw:PermW 8 w):PermW 8 (revBlk w):=by
  have hr:=hw.rotate 7
  exact ⟨List.nodup_reverse.mpr hr.1,by simp [revBlk,hr.2.1],
    fun a=>by simp only [revBlk,List.mem_reverse];exact hr.2.2 a⟩
theorem revBlk_rotate7 {w:List ℕ} (hw:w.length=8):(revBlk w).rotate 7=w.reverse:=by
  match w,hw with | [_,_,_,_,_,_,_,_],_=>rfl
theorem isRotated_reverse {u v:List ℕ} (h:u ~r v):u.reverse ~r v.reverse:=by
  rcases h with ⟨n,rfl⟩
  rw [List.rotate_eq_drop_append_take_mod,List.reverse_append]
  have h1:u.reverse=(u.drop (n%u.length)).reverse++(u.take (n%u.length)).reverse:=by
    conv_lhs=>rw [←List.take_append_drop (n%u.length) u]
    rw [List.reverse_append]
  rw [h1]
  exact List.isRotated_append
theorem isRotated_revBlk_iff {u v:List ℕ} (hu:u.length=8) (hv:v.length=8) :
    revBlk u ~r revBlk v<->u ~r v:=by
  constructor
  · intro h
    have hr:=isRotated_reverse h
    unfold revBlk at hr
    rw [List.reverse_reverse,List.reverse_reverse] at hr
    exact (show u ~r u.rotate 7 from ⟨7,rfl⟩).trans (hr.trans (List.IsRotated.symm ⟨7,rfl⟩))
  · intro h
    have hr:u.rotate 7 ~r v.rotate 7:=(List.IsRotated.symm ⟨7,rfl⟩).trans (h.trans ⟨7,rfl⟩)
    exact isRotated_reverse hr
theorem wlink_revBlk {u v:List ℕ} {d:ℕ} (hu:u.length=8) (hv:v.length=8) (hd:d<=8)
    (h:WLink 8 d u v):WLink 8 d (revBlk v) (revBlk u):=by
  unfold WLink at h ⊢
  rw [revBlk_rotate7 hv]
  have h1:v.reverse.drop d=(v.take (8 - d)).reverse:=by
    rw [List.drop_reverse,hv]
  have h2:(revBlk u).take (8 - d)=((u.rotate 7).drop d).reverse:=by
    unfold revBlk
    rw [List.take_reverse,List.length_rotate,hu,show 8 - (8 - d)=d by omega]
  rw [h1,h2,h]
theorem doorW_revBlk_doorW {u:List ℕ} (hu:u.length=8) :
    doorW ((revBlk (doorW (u.rotate 7))).rotate 7)=revBlk u:=by
  match u,hu with | [_,_,_,_,_,_,_,_],_=>rfl
theorem revBlk_pieceBlkW {p:List ℕ} (hp:p.length=8) {k:ℕ} (hk:k<=7) :
    ∀ s<k,pieceBlkW (revBlk (pieceBlkW p (k - 1))) s=revBlk (pieceBlkW p (k - 1 - s)):=by
  have hlen:∀ j,(pieceBlkW p j).length=8:=fun j=>by
    induction j with
    | zero=>exact hp
    | succ j' ih =>
      change (doorW ((pieceBlkW p j').rotate 7)).length=8
      have hr:((pieceBlkW p j').rotate 7).length=8:=by rw [List.length_rotate];exact ih
      match (pieceBlkW p j').rotate 7,hr with | [_,_,_,_,_,_,_,_],_=>rfl
  intro s;induction s with
  | zero=>intro _;simp [pieceBlkW]
  | succ s' ih =>
    intro hs
    change doorW ((pieceBlkW (revBlk (pieceBlkW p (k - 1))) s').rotate 7)=_
    rw [ih (by omega)]
    have hstep:pieceBlkW p (k - 1 - s')=doorW ((pieceBlkW p (k - 1 - (s'+1))).rotate 7):=by
      have:k - 1 - s'=(k - 1 - (s'+1))+1:=by omega
      rw [this];rfl
    rw [hstep,doorW_revBlk_doorW (hlen _)]
theorem map_revBlk {f:ℕ->ℕ} {w:List ℕ}:(revBlk w).map f=revBlk (w.map f):=by
  unfold revBlk;rw [List.map_reverse,List.map_rotate]
def revPiece (P:List (List ℕ)):List (List ℕ):=(P.map revBlk).reverse
def revChain (L:List (List (List ℕ))):List (List (List ℕ)):=(L.map revPiece).reverse
theorem revPiece_length (P:List (List ℕ)):(revPiece P).length=P.length:=by
  simp [revPiece]
theorem revPiece_ne_nil {P:List (List ℕ)} (h:P≠[]):revPiece P≠[]:=by
  intro he;apply h
  have:=congrArg List.length he
  simp [revPiece] at this;exact this
theorem revPiece_head {P:List (List ℕ)} (h:P≠[]) :
    (revPiece P).head (revPiece_ne_nil h)=revBlk (P.getLast h):=by
  simp only [revPiece,List.head_reverse,List.getLast_map]
theorem revPiece_getLast {P:List (List ℕ)} (h:P≠[]) :
    (revPiece P).getLast (revPiece_ne_nil h)=revBlk (P.head h):=by
  simp only [revPiece,List.getLast_reverse,List.head_map]
theorem revChain_flatten (L:List (List (List ℕ))) :
    (revChain L).flatten=(L.flatten.map revBlk).reverse:=by
  induction L with
  | nil=>rfl
  | cons P tl ih =>
    unfold revChain at ih ⊢
    simp only [List.map_cons,List.reverse_cons,List.flatten_append,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.map_append,List.reverse_append]
    rw [ih];rfl
theorem revChain_append (L1 L2:List (List (List ℕ))) :
    revChain (L1++L2)=revChain L2++revChain L1:=by
  simp [revChain]
theorem revPiece_pieceWords {p:List ℕ} (hp:p.length=8) {k:ℕ} (hk1:1<=k) (hk7:k<=7) :
    revPiece (pieceWords p k)=pieceWords (revBlk (pieceBlkW p (k - 1))) k:=by
  apply List.ext_getElem
  · simp [revPiece,pieceWords]
  · intro i hi1 hi2
    have hik:i<k:=by simpa [pieceWords] using hi2
    simp only [revPiece,pieceWords,List.getElem_reverse,List.getElem_map,List.getElem_range,
      List.length_map,List.length_range]
    exact (revBlk_pieceBlkW hp hk7 i hik).symm
theorem isChain_reverse_symm {α:Type} {R:α->α->Prop} {l:List α}
    (h:List.IsChain R l):List.IsChain (fun a b=>R b a) l.reverse:=by
  rw [List.isChain_iff_getElem] at h ⊢
  intro i hi
  simp only [List.length_reverse] at hi
  simp only [List.getElem_reverse]
  have hlt:l.length - 1 - (i+1)+1<l.length:=by omega
  have hget:=h (l.length - 1 - (i+1)) hlt
  have heq:l.length - 1 - (i+1)+1=l.length - 1 - i:=by omega
  simpa only [heq] using hget
theorem isWChain_revChain {L:List (List (List ℕ))} (hL:IsWChain 8 L) :
    IsWChain 8 (revChain L):=by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro P hP w hw
    rcases List.mem_map.mp (List.mem_reverse.mp hP) with ⟨P0,hP0,rfl⟩
    rcases List.mem_map.mp (List.mem_reverse.mp hw) with ⟨w0,hw0,rfl⟩
    exact permW_revBlk (hL.words P0 hP0 w0 hw0)
  · intro P hP
    rcases List.mem_map.mp (List.mem_reverse.mp hP) with ⟨P0,hP0,rfl⟩
    exact revPiece_ne_nil (hL.pieces_ne P0 hP0)
  · intro P hP
    rcases List.mem_map.mp (List.mem_reverse.mp hP) with ⟨P0,hP0,rfl⟩
    rw [revPiece_length];exact hL.size_le P0 hP0
  · intro P hP
    rcases List.mem_map.mp (List.mem_reverse.mp hP) with ⟨P0,hP0,rfl⟩
    unfold revPiece
    have hr:=isChain_reverse_symm (hL.doors P0 hP0)
    rw [←List.map_reverse,List.isChain_map]
    refine List.isChain_iff_getElem.mpr (fun i hi=>?_)
    have hget:=List.isChain_iff_getElem.mp hr i hi
    have hu:P0.reverse[i+1]∈P0:=List.mem_reverse.mp (List.getElem_mem _)
    have hv:P0.reverse[i]∈P0:=List.mem_reverse.mp (List.getElem_mem _)
    exact wlink_revBlk (hL.words P0 hP0 _ hu).2.1 (hL.words P0 hP0 _ hv).2.1 (by omega) hget
  · unfold revChain
    have hr:=isChain_reverse_symm hL.seams
    rw [←List.map_reverse,List.isChain_map]
    refine List.isChain_iff_getElem.mpr (fun i hi=>?_)
    intro hP hQ
    have hget:=List.isChain_iff_getElem.mp hr i hi
    have hP0m:L.reverse[i]∈L:=List.mem_reverse.mp (List.getElem_mem _)
    have hQ0m:L.reverse[i+1]∈L:=List.mem_reverse.mp (List.getElem_mem _)
    have hneP0:=hL.pieces_ne _ hP0m
    have hneQ0:=hL.pieces_ne _ hQ0m
    rw [revPiece_getLast hneP0,revPiece_head hneQ0]
    exact wlink_revBlk (hL.words _ hQ0m _ (List.getLast_mem hneQ0)).2.1
      (hL.words _ hP0m _ (List.head_mem hneP0)).2.1 (by omega) (hget hneQ0 hneP0)
  · rw [revChain_flatten,List.pairwise_reverse,List.pairwise_map]
    refine hL.classes.imp_of_mem (fun {a b} ha hb hnr hrot=>?_)
    have haP:PermW 8 a:=by
      rcases List.mem_flatten.mp ha with ⟨P,hP,haP⟩;exact hL.words P hP a haP
    have hbP:PermW 8 b:=by
      rcases List.mem_flatten.mp hb with ⟨P,hP,hbP⟩;exact hL.words P hP b hbP
    exact hnr ((isRotated_revBlk_iff hbP.2.1 haP.2.1).mp hrot).symm
theorem wdef_revChain (L:List (List (List ℕ))) :
    wdef 8 (revChain L)=(wdef 8 L).reverse:=by
  unfold wdef revChain
  rw [List.map_reverse,List.map_map]
  congr 1
  apply List.map_congr_left
  intro P _;dsimp only [Function.comp_def];rw [revPiece_length]
theorem revBlk_range8_rotate7 :
    (revBlk (List.range' 1 8)).rotate 7=[8,7,6,5,4,3,2,1] ∧
    enc8 [8,7,6,5,4,3,2,1]=0xfac688:=⟨rfl,by decide⟩
def revBlk24 (x:Nat):Nat:=
  let d0:=Nat.land (Nat.shiftRight x 21) 7
  let d1:=Nat.land (Nat.shiftRight x 18) 7
  let d2:=Nat.land (Nat.shiftRight x 15) 7
  let d3:=Nat.land (Nat.shiftRight x 12) 7
  let d4:=Nat.land (Nat.shiftRight x 9) 7
  let d5:=Nat.land (Nat.shiftRight x 6) 7
  let d6:=Nat.land (Nat.shiftRight x 3) 7
  let d7:=Nat.land x 7
  Nat.lor (Nat.shiftLeft d6 21) (Nat.lor (Nat.shiftLeft d5 18) (Nat.lor (Nat.shiftLeft d4 15)
    (Nat.lor (Nat.shiftLeft d3 12) (Nat.lor (Nat.shiftLeft d2 9) (Nat.lor (Nat.shiftLeft d1 6)
      (Nat.lor (Nat.shiftLeft d0 3) d7))))))
def packU4 (u0:Nat):Nat:=
  let d0:=Nat.land (Nat.shiftRight u0 21) 7
  let d1:=Nat.land (Nat.shiftRight u0 18) 7
  let d2:=Nat.land (Nat.shiftRight u0 15) 7
  let d3:=Nat.land (Nat.shiftRight u0 12) 7
  let d4:=Nat.land (Nat.shiftRight u0 9) 7
  let d5:=Nat.land (Nat.shiftRight u0 6) 7
  let d6:=Nat.land (Nat.shiftRight u0 3) 7
  let d7:=Nat.land u0 7
  Nat.lor d0 (Nat.lor (Nat.shiftLeft d1 4) (Nat.lor (Nat.shiftLeft d2 8) (Nat.lor (Nat.shiftLeft d3 12)
    (Nat.lor (Nat.shiftLeft d4 16) (Nat.lor (Nat.shiftLeft d5 20) (Nat.lor (Nat.shiftLeft d6 24) (Nat.shiftLeft d7 28)))))))
def isPerm24 (x:Nat):Bool:=
  let d0:=Nat.land (Nat.shiftRight x 21) 7
  let d1:=Nat.land (Nat.shiftRight x 18) 7
  let d2:=Nat.land (Nat.shiftRight x 15) 7
  let d3:=Nat.land (Nat.shiftRight x 12) 7
  let d4:=Nat.land (Nat.shiftRight x 9) 7
  let d5:=Nat.land (Nat.shiftRight x 6) 7
  let d6:=Nat.land (Nat.shiftRight x 3) 7
  let d7:=Nat.land x 7
  let mask:=Nat.lor (Nat.shiftLeft 1 d0) (Nat.lor (Nat.shiftLeft 1 d1)
    (Nat.lor (Nat.shiftLeft 1 d2) (Nat.lor (Nat.shiftLeft 1 d3)
    (Nat.lor (Nat.shiftLeft 1 d4) (Nat.lor (Nat.shiftLeft 1 d5)
    (Nat.lor (Nat.shiftLeft 1 d6) (Nat.shiftLeft 1 d7)))))))
  Nat.beq mask 255&&Nat.blt x 0x1000000
noncomputable def slotU0 (e:Nat):Nat:=
  let y:=Nat.land e 0xffffff
  sel(Nat.beq (Nat.land (Nat.shiftRight e 30) 1) 1,unseam5 y,y)
inductive PieceTrie where
  | empty
  | leaf (xs:List (Nat × Nat))
  | node (l r:PieceTrie)
noncomputable def PieceTrie.insert (x len:Nat):Nat->Nat->PieceTrie->PieceTrie
  | 0,_,.empty=>.leaf [(x,len)]
  | 0,_,.leaf xs=>.leaf ((x,len)::xs)
  | 0,_,.node l r=>.node l r
  | d+1,k,.empty =>
    sel(Nat.beq (Nat.land k 1) 0,
      .node (PieceTrie.insert x len d (Nat.shiftRight k 1) .empty) .empty,
      .node .empty (PieceTrie.insert x len d (Nat.shiftRight k 1) .empty))
  | _+1,_,.leaf xs=>.leaf xs
  | d+1,k,.node l r =>
    sel(Nat.beq (Nat.land k 1) 0,
      .node (PieceTrie.insert x len d (Nat.shiftRight k 1) l) r,
      .node l (PieceTrie.insert x len d (Nat.shiftRight k 1) r))
noncomputable def PieceTrie.memGe (x len:Nat):Nat->Nat->PieceTrie->Bool
  | _,_,.empty=>false
  | _,_,.leaf xs=>xs.any (fun p=>Nat.beq p.1 x&&Nat.ble len p.2)
  | 0,_,.node _ _=>false
  | d+1,k,.node l r =>
    sel(Nat.beq (Nat.land k 1) 0,
      PieceTrie.memGe x len d (Nat.shiftRight k 1) l,
      PieceTrie.memGe x len d (Nat.shiftRight k 1) r)
def idStartByH (h:Nat):Nat:=
  match h with
  | 0=>0x72ee88 | 1=>0x9774c8 | 2=>0xbba708
  | 3=>0xdd3948 | 4=>0xe9cb88 | _=>0x4e5dc8
def idLastRevByH (h k:Nat):Nat:=
  revBlk24 (match h,k with
    | 0,1=>0x72ee88 | 0,2=>0x977458 | 0,3=>0xbba2e0 | 0,4=>0xdd1728 | 0,5=>0xe8b970 | 0,6=>0x45cbb8 | 0,_=>0x2e5dd0
    | 1,1=>0x9774c8 | 1,2=>0xbba660 | 1,3=>0xdd3328 | 1,4=>0xe99970 | 1,5=>0x4ccbb8 | 1,6=>0x665dd0 | 1,_=>0x32ee98
    | 2,1=>0xbba708 | 2,2=>0xdd3868 | 2,3=>0xe9c370 | 2,4=>0x4e1bb8 | 2,5=>0x70ddd0 | 2,6=>0x86ee98 | 2,_=>0x3774e0
    | 3,1=>0xdd3948 | 3,2=>0xe9ca70 | 3,3=>0x4e53b8 | 3,4=>0x729dd0 | 3,5=>0x94ee98 | 3,6=>0xa774e0 | 3,_=>0x3ba728
    | 4,1=>0xe9cb88 | 4,2=>0x4e5c78 | 4,3=>0x72e3d0 | 4,4=>0x971e98 | 4,5=>0xb8f4e0 | 4,6=>0xc7a728 | 4,_=>0x3d3970
    | _,1=>0x4e5dc8 | _,2=>0x72ee50 | _,3=>0x977298 | _,4=>0xbb94e0 | _,5=>0xdca728 | _,6=>0xe53970 | _,_=>0x29cbb8)
noncomputable def addSlotPiecesGo (u4 zLim limLast:Nat):Nat->PieceTrie->PieceTrie
  | 0,acc=>acc
  | h+1,acc =>
    let len:=sel(Nat.blt h zLim,7,sel(Nat.beq h zLim,limLast,0))
    let acc':=sel(Nat.beq len 0,acc,
      let key:=compose24 u4 (idLastRevByH h len)
      PieceTrie.insert key len 7 key acc)
    addSlotPiecesGo u4 zLim limLast h acc'
noncomputable def addSlotPieces (e:Nat) (t:PieceTrie):PieceTrie:=
  let u4:=packU4 (slotU0 e)
  let lim:=Nat.land (Nat.shiftRight e 24) 63
  addSlotPiecesGo u4 (Nat.shiftRight lim 3) (Nat.land lim 7) 6 t
noncomputable def histSlots:Nat->Nat->List Nat
  | 0,_=>[]
  | n+1,h =>
    sel(Nat.beq h 0,[],
      let e:=Nat.land h 0xffffffffffffffff
      sel(Nat.beq e 0,histSlots n (Nat.shiftRight h 64),e::histSlots n (Nat.shiftRight h 64)))
noncomputable def histDefSumF:Nat->Nat->Nat
  | 0,_=>0
  | n+1,h =>
    sel(Nat.beq h 0,0,
      let e:=Nat.land h 0xffffffffffffffff
      Nat.add (sel(Nat.beq e 0,0,Nat.sub 7 (Nat.land (Nat.shiftRight e 24) 7))) (histDefSumF n (Nat.shiftRight h 64)))
noncomputable def checkOneHit (hr:HitRec):Bool:=
  let fwdSlots:=histSlots 8 hr.curHist++histSlots 80 hr.hist
  let revSlots:=histSlots 80 hr.revHist
  let fwdTrie:=fwdSlots.foldl (fun acc e=>addSlotPieces e acc) .empty
  let slotsOk (ss:List Nat):Bool:=
    ss.all fun e =>
      let u0:=slotU0 e
      isPerm24 u0&&Nat.beq (inv32 u0) (Nat.shiftRight e 32)
  let revPiecesOk:Bool:=
    revSlots.all fun e =>
      let u4:=packU4 (slotU0 e)
      let lim:=Nat.land (Nat.shiftRight e 24) 63
      let zLim:=Nat.shiftRight lim 3
      let limLast:=Nat.land lim 7
      let chkH (h:Nat):Bool:=
        let len:=sel(Nat.blt h zLim,7,sel(Nat.beq h zLim,limLast,0))
        sel(Nat.beq len 0,true,
          let key:=compose24 u4 (idStartByH h)
          PieceTrie.memGe key len 7 key fwdTrie)
      chkH 0&&chkH 1&&chkH 2&&chkH 3&&chkH 4&&chkH 5
  Nat.beq hr.revY 0xfac688 &&
  Nat.ble 62 hr.sc20 &&
  Nat.ble hr.sc20 64 &&
  Nat.ble hr.dAcc 110 &&
  Nat.beq (Nat.shiftRight hr.hist (80*64)) 0 &&
  Nat.beq (Nat.shiftRight hr.curHist (8*64)) 0 &&
  Nat.beq (Nat.shiftRight hr.revHist (80*64)) 0 &&
  Nat.beq (histDefSumF 80 hr.hist) hr.dAcc &&
  slotsOk fwdSlots&&slotsOk revSlots&&revPiecesOk
theorem hits22_rev_ok:hits22.all checkOneHit=true:=by decide +kernel
theorem idStartByH_eq:∀ h<6,idStartByH h=blkOf (seam5 (stepZPow h pId24)) 0:=by decide
theorem idLastRevByH_eq:∀ h<6,∀ len,1 ≤ len->len ≤ 7 →
    idLastRevByH h len=revBlk24 (blkOf (seam5 (stepZPow h pId24)) (len - 1)):=by decide
def dec8 (x:ℕ):List ℕ:=
  [x / 2^21%8+1,x / 2^18%8+1,x / 2^15%8+1,x / 2^12%8+1,
   x / 2^9%8+1,x / 2^6%8+1,x / 2^3%8+1,x%8+1]
theorem enc8_dec8 {x:ℕ} (hx:x<2^24):enc8 (dec8 x)=x:=by
  have hd:∀ n k,(n / 2^(k+3))*8+(n / 2^k)%8=n / 2^k:=fun n k=>by
    rw [Nat.pow_add,← Nat.div_div_eq_div_mul,Nat.mul_comm _ 8];exact Nat.div_add_mod (n / 2^k) 8
  have htop:(x / 2^21)%8=x / 2^21:=Nat.mod_eq_of_lt (by
    rw [Nat.div_lt_iff_lt_mul (by decide)];exact hx)
  unfold dec8;rw [enc8_eight];simp only [Nat.add_sub_cancel];unfold pack8
  rw [htop,hd x 18,hd x 15,hd x 12,hd x 9,hd x 6,hd x 3]
  rw [show (x / 2^3)*8+x%8=8*(x / 8)+x%8 by rw [Nat.mul_comm];rfl]
  exact Nat.div_add_mod x 8
theorem permW_dec8_of_isPerm24 {x:ℕ} (h:isPerm24 x=true):PermW 8 (dec8 x):=by
  unfold isPerm24 at h;simp only [Bool.and_eq_true] at h
  have hlt:x<2^24:=Nat.le_of_ble_eq_true h.2
  have hmask:Nat.lor (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight x 21) 7))
      (Nat.lor (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight x 18) 7))
      (Nat.lor (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight x 15) 7))
      (Nat.lor (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight x 12) 7))
      (Nat.lor (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight x 9) 7))
      (Nat.lor (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight x 6) 7))
      (Nat.lor (Nat.shiftLeft 1 (Nat.land (Nat.shiftRight x 3) 7))
        (Nat.shiftLeft 1 (Nat.land x 7))))))))=255:=Nat.eq_of_beq_eq_true h.1
  have hdig:∀ k,Nat.land (Nat.shiftRight x k) 7=x / 2^k%8:=fun k=>by
    rw [shiftRight_eq_div0,show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];rfl
  have hdig0:Nat.land x 7=x%8:=by rw [show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];rfl
  rw [hdig,hdig,hdig,hdig,hdig,hdig,hdig,hdig0] at hmask
  set b0:=x / 2^21%8;set b1:=x / 2^18%8;set b2:=x / 2^15%8;set b3:=x / 2^12%8
  set b4:=x / 2^9%8;set b5:=x / 2^6%8;set b6:=x / 2^3%8;set b7:=x%8
  have hcov:∀ j<8,j∈[b0,b1,b2,b3,b4,b5,b6,b7]:=by
    intro j hj
    have htb:=congrArg (fun n=>n.testBit j) hmask
    have h255:(255:ℕ).testBit j=true:=by
      have:(255:ℕ)=2^8 - 1:=by decide
      rw [this,Nat.testBit_two_pow_sub_one];exact decide_eq_true hj
    rw [h255] at htb
    have h1tb:∀ d,(Nat.shiftLeft 1 d).testBit j=decide (d=j):=fun d=>by
      change (1 <<< d).testBit j=decide (d=j)
      rw [Nat.testBit_shiftLeft]
      by_cases hle:d<=j
      · by_cases heq:d=j
        · subst heq;simp
        · have hne:j - d≠0:=by omega
          have hf:(1:ℕ).testBit (j - d)=false:=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide:1<2^1) (Nat.pow_le_pow_right (by omega) (by omega)))
          simp [hle,heq,hf]
      · have hne:d≠j:=by omega
        simp [hle,hne]
    change ((1 <<< b0) ||| ((1 <<< b1) ||| ((1 <<< b2) ||| ((1 <<< b3) |||
      ((1 <<< b4) ||| ((1 <<< b5) ||| ((1 <<< b6) ||| (1 <<< b7)))))))).testBit j=true at htb
    simp only [Nat.testBit_or,Bool.or_eq_true,show ∀ d,(1 <<< d).testBit j=decide (d=j) from h1tb,
      decide_eq_true_eq] at htb
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rcases htb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl<;>simp
  clear h hlt hmask hdig hdig0
  have hmem_dec:∀ a,a∈dec8 x<->1 ≤ a/\a ≤ 8:=by
    intro a;constructor
    · intro ha;unfold dec8 at ha
      simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨Nat.succ_pos _,Nat.succ_le_of_lt (Nat.mod_lt _ (by decide))⟩
    · intro ⟨h1,h8⟩
      have hm:=hcov (a - 1) (by omega)
      have ha_eq:∀ y,a - 1=y->a=y+1:=fun y hy=>by omega
      unfold dec8;simp only [List.mem_cons,List.not_mem_nil,or_false] at hm ⊢
      rcases hm with h0 | h0 | h0 | h0 | h0 | h0 | h0 | h0
      · exact Or.inl (ha_eq _ h0)
      · exact Or.inr (Or.inl (ha_eq _ h0))
      · exact Or.inr (Or.inr (Or.inl (ha_eq _ h0)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (ha_eq _ h0))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ha_eq _ h0)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ha_eq _ h0))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (ha_eq _ h0)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (ha_eq _ h0)))))))
  have hnd:(dec8 x).Nodup:=by
    have hnodup_of_sub:∀ (a b:List ℕ),a.Nodup->a ⊆ b->b.length ≤ a.length->b.Nodup:=by
      intro a;induction a with
      | nil=>intro b _ _ hlen;cases b with | nil=>exact List.nodup_nil | cons _ _=>simp at hlen
      | cons y ys ih =>
        intro b hna hsub hlen
        have hyb:y∈b:=hsub List.mem_cons_self
        have hpb:=List.perm_cons_erase hyb
        have hys_sub:ys ⊆ b.erase y:=fun z hz=>by
          have hzb:z∈b:=hsub (List.mem_cons_of_mem y hz)
          have hne:z≠y:=fun he=>(List.nodup_cons.mp hna).1 (he▸hz)
          exact (List.mem_erase_of_ne hne).mpr hzb
        have hlen':(b.erase y).length<=ys.length:=by
          have:=hpb.length_eq;simp only [List.length_cons] at this hlen;omega
        have hnd_e:=ih (b.erase y) (List.nodup_cons.mp hna).2 hys_sub hlen'
        have hnot_in:y ∉ b.erase y:=fun hy_in=>by
          have hys_len:(b.erase y).length<ys.length+1:=by omega
          have hsub_all:ys.Perm (b.erase y):=by
            have hle_c:∀ (u v:List ℕ),u.Nodup->v.Nodup->u ⊆ v->v.length ≤ u.length->u.Perm v:=by
              intro u;induction u with
              | nil=>intro v _ _ _ hl;cases v with | nil=>exact List.Perm.nil | cons _ _=>simp at hl
              | cons u0 us ihu =>
                intro v hnu hnv hs hl
                have hu0v:u0∈v:=hs List.mem_cons_self
                have hpv:=List.perm_cons_erase hu0v
                have hs':us ⊆ v.erase u0:=fun z hz=>by
                  have hne:z≠u0:=fun he=>(List.nodup_cons.mp hnu).1 (he▸hz)
                  exact (List.mem_erase_of_ne hne).mpr (hs (List.mem_cons_of_mem u0 hz))
                have hl':(v.erase u0).length<=us.length:=by
                  have:=hpv.length_eq;simp only [List.length_cons] at this hl;omega
                exact (List.Perm.cons u0 (ihu (v.erase u0) (List.nodup_cons.mp hnu).2
                  (List.nodup_cons.mp (hpv.nodup_iff.mp hnv)).2 hs' hl')).trans hpv.symm
            exact hle_c ys (b.erase y) (List.nodup_cons.mp hna).2 hnd_e hys_sub hlen'
          exact (List.nodup_cons.mp hna).1 (hsub_all.mem_iff.mpr hy_in)
        exact hpb.nodup_iff.mpr (List.nodup_cons.mpr ⟨hnot_in,hnd_e⟩)
    exact hnodup_of_sub (List.range' 1 8) (dec8 x) (by decide)
      (fun a ha=>by rw [hmem_dec];rw [List.mem_range'_1] at ha;omega) (Nat.le_refl 8)
  exact ⟨hnd,rfl,hmem_dec⟩
theorem inv32_enc8_inj {u v:List ℕ} (hu:PermW 8 u) (hv:PermW 8 v)
    (h:inv32 (enc8 u)=inv32 (enc8 v)):u=v:=by
  have hrel:∀ a∈u,relab u a=relab v a:=by
    intro a ha
    have hav:a∈v:=(hv.2.2 a).mpr ((hu.2.2 a).mp ha)
    have h1:=inv32_nibble_relab hu ha
    have h2:=inv32_nibble_relab hv hav
    rw [h] at h1
    have hr1:=relab_range ha;have hr2:=relab_range hav
    omega
  have hm:u.map (relab v)=v.map (relab v):=by
    have h1:u.map (relab v)=u.map (relab u):=List.map_congr_left (fun a ha=>(hrel a ha).symm)
    rw [h1,map_relab_self hu.1,hu.2.1,map_relab_self hv.1,hv.2.1]
  have huv:∀ a∈u,a∈v:=fun a ha=>(hv.2.2 a).mpr ((hu.2.2 a).mp ha)
  have hvv:∀ a∈v,a∈v:=fun _ ha=>ha
  have:=congrArg (List.map (unrelab v)) hm
  rwa [map_unrelab_relab huv,map_unrelab_relab hvv] at this
theorem pack8_div_mod0 {b0 b1 b2 b3 b4 b5 b6 b7:ℕ}
    (h0:b0<8) (h1:b1<8) (h2:b2<8) (h3:b3<8)
    (h4:b4<8) (h5:b5<8) (h6:b6<8) (h7:b7<8) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^21%8=b0 ∧
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^18%8=b1 ∧
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^15%8=b2 ∧
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^12%8=b3 ∧
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^9%8=b4 ∧
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^6%8=b5 ∧
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^3%8=b6 ∧
    pack8 b0 b1 b2 b3 b4 b5 b6 b7%8=b7:=by
  have hd:∀ a b,b<8->(a*8+b) / 8=a:=fun a b hb=>by
    rw [Nat.mul_comm,Nat.mul_add_div (by omega),Nat.div_eq_of_lt hb,Nat.add_zero]
  have hm:∀ a b,b<8->(a*8+b)%8=b:=fun a b hb=>by
    rw [Nat.mul_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt hb]
  have hs:∀ n k,n / 2^(3*(k+1))=(n / 8) / 2^(3*k):=fun n k=>by
    rw [show 3*(k+1)=3+3*k by omega,Nat.pow_add,← Nat.div_div_eq_div_mul]
  unfold pack8
  refine ⟨?_,?_,?_,?_,?_,?_,?_,hm _ b7 h7⟩
  · change _ / 2^(3*7)%8=b0
    rw [hs,hd _ b7 h7,hs,hd _ b6 h6,hs,hd _ b5 h5,hs,hd _ b4 h4,hs,hd _ b3 h3,hs,hd _ b2 h2]
    change _ / 8%8=b0;rw [hd _ b1 h1];exact Nat.mod_eq_of_lt h0
  · change _ / 2^(3*6)%8=b1
    rw [hs,hd _ b7 h7,hs,hd _ b6 h6,hs,hd _ b5 h5,hs,hd _ b4 h4,hs,hd _ b3 h3]
    change _ / 8%8=b1;rw [hd _ b2 h2];exact hm _ b1 h1
  · change _ / 2^(3*5)%8=b2
    rw [hs,hd _ b7 h7,hs,hd _ b6 h6,hs,hd _ b5 h5,hs,hd _ b4 h4]
    change _ / 8%8=b2;rw [hd _ b3 h3];exact hm _ b2 h2
  · change _ / 2^(3*4)%8=b3
    rw [hs,hd _ b7 h7,hs,hd _ b6 h6,hs,hd _ b5 h5]
    change _ / 8%8=b3;rw [hd _ b4 h4];exact hm _ b3 h3
  · change _ / 2^(3*3)%8=b4
    rw [hs,hd _ b7 h7,hs,hd _ b6 h6]
    change _ / 8%8=b4;rw [hd _ b5 h5];exact hm _ b4 h4
  · change _ / 2^(3*2)%8=b5
    rw [hs,hd _ b7 h7]
    change _ / 8%8=b5;rw [hd _ b6 h6];exact hm _ b5 h5
  · change _ / 8%8=b6;rw [hd _ b7 h7];exact hm _ b6 h6
theorem revBlk24_enc8 {w:List ℕ} (hw:PermW 8 w) :
    revBlk24 (enc8 w)=enc8 (revBlk w):=by
  rcases permW8_digits hw with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,rfl⟩
  rw [revBlk_eight,enc8_eight,enc8_eight];simp only [Nat.add_sub_cancel]
  unfold revBlk24;dsimp only
  have hdig:∀ k,Nat.land (Nat.shiftRight (pack8 b0 b1 b2 b3 b4 b5 b6 b7) k) 7 =
      pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^k%8:=fun k=>by
    rw [shiftRight_eq_div0,show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];rfl
  have hdig0:Nat.land (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 7=pack8 b0 b1 b2 b3 b4 b5 b6 b7%8:=by
    rw [show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];rfl
  rw [hdig,hdig,hdig,hdig,hdig,hdig,hdig,hdig0]
  have ⟨hs0,hs1,hs2,hs3,hs4,hs5,hs6,hs7⟩:=pack8_div_mod0 h0 h1 h2 h3 h4 h5 h6 h7
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,hs7]
  have hstep_lt:∀ {a b k:ℕ},a<8->b<2^k->a*2^k+b<2^(k+3):=fun {a b k} ha hb=>by
    rw [Nat.pow_add]
    calc a*2^k+b<a*2^k+2^k:=Nat.add_lt_add_left hb _
      _=(a+1)*2^k:=by rw [Nat.add_mul,Nat.one_mul]
      _<=8*2^k:=Nat.mul_le_mul_right _ ha
      _=2^k*2^3:=by rw [Nat.mul_comm];rfl
  have hl1:b0*2^3+b7<2^6:=hstep_lt h0 h7
  have hl2:b1*2^6+(b0*2^3+b7)<2^9:=hstep_lt h1 hl1
  have hl3:b2*2^9+(b1*2^6+(b0*2^3+b7))<2^12:=hstep_lt h2 hl2
  have hl4:b3*2^12+(b2*2^9+(b1*2^6+(b0*2^3+b7)))<2^15:=hstep_lt h3 hl3
  have hl5:b4*2^15+(b3*2^12+(b2*2^9+(b1*2^6+(b0*2^3+b7))))<2^18:=hstep_lt h4 hl4
  have hl6:b5*2^18+(b4*2^15+(b3*2^12+(b2*2^9+(b1*2^6+(b0*2^3+b7)))))<2^21:=hstep_lt h5 hl5
  rw [lor_shiftLeft_add0 (k:=3) h7,lor_shiftLeft_add0 (k:=6) hl1,
      lor_shiftLeft_add0 (k:=9) hl2,lor_shiftLeft_add0 (k:=12) hl3,
      lor_shiftLeft_add0 (k:=15) hl4,lor_shiftLeft_add0 (k:=18) hl5,
      lor_shiftLeft_add0 (k:=21) hl6]
  unfold pack8;ring
theorem testBit_shiftLeft4_lt8 {d k c i:ℕ} (hd:d<8) (hi:i<3) :
    (Nat.shiftLeft d (4*k)).testBit (4*c+i)=if k=c then d.testBit i else false:=by
  change (d <<< (4*k)).testBit (4*c+i)=_
  rw [Nat.testBit_shiftLeft]
  by_cases hkc:k=c
  · subst hkc;simp [show 4*k+i - 4*k=i by omega]
  · simp only [hkc,↓reduceIte]
    by_cases hle:4*k<=4*c+i
    · have hge3:3<=4*c+i - 4*k:=by omega
      have hlt:d<2^(4*c+i - 4*k):=
        Nat.lt_of_lt_of_le (show d<2^3 from hd) (Nat.pow_le_pow_right (n:=2) (by decide) hge3)
      simp [hle,Nat.testBit_lt_two_pow hlt]
    · simp [hle]
theorem packU4_nibble {u0:List ℕ} (hu0:PermW 8 u0) {c:ℕ} (hc:c<8) :
    Nat.land (Nat.shiftRight (packU4 (enc8 u0)) (Nat.shiftLeft c 2)) 7=unrelab u0 (c+1) - 1:=by
  rcases permW8_digits hu0 with ⟨b0,b1,b2,b3,b4,b5,b6,b7,h0,h1,h2,h3,h4,h5,h6,h7,rfl⟩
  rw [enc8_eight];simp only [Nat.add_sub_cancel]
  unfold packU4;dsimp only
  have hdig:∀ k,Nat.land (Nat.shiftRight (pack8 b0 b1 b2 b3 b4 b5 b6 b7) k) 7 =
      pack8 b0 b1 b2 b3 b4 b5 b6 b7 / 2^k%8:=fun k=>by
    rw [shiftRight_eq_div0,show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];rfl
  have hdig0:Nat.land (pack8 b0 b1 b2 b3 b4 b5 b6 b7) 7=pack8 b0 b1 b2 b3 b4 b5 b6 b7%8:=by
    rw [show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];rfl
  rw [hdig,hdig,hdig,hdig,hdig,hdig,hdig,hdig0]
  have ⟨hs0,hs1,hs2,hs3,hs4,hs5,hs6,hs7⟩:=pack8_div_mod0 h0 h1 h2 h3 h4 h5 h6 h7
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,hs7]
  have hshc:Nat.shiftLeft c 2=4*c:=by rw [shiftLeft_eq_mul0];omega
  rw [hshc]
  clear hdig hdig0 hs0 hs1 hs2 hs3 hs4 hs5 hs6 hs7
  apply Nat.eq_of_testBit_eq;intro i
  change (((b0 ||| ((b1 <<< 4) ||| ((b2 <<< 8) ||| ((b3 <<< 12) ||| ((b4 <<< 16) ||| ((b5 <<< 20) ||| ((b6 <<< 24) ||| (b7 <<< 28)))))))) >>> (4*c)) &&& 7).testBit i=_
  rw [Nat.testBit_and,Nat.testBit_shiftRight]
  by_cases hi:i<3
  · have h7i:(7:ℕ).testBit i=true:=by
      have:(7:ℕ)=2^3 - 1:=by decide
      rw [this,Nat.testBit_two_pow_sub_one];exact decide_eq_true hi
    rw [h7i,Bool.and_true]
    simp only [Nat.testBit_or]
    have h0':b0.testBit (4*c+i)=if 0=c then b0.testBit i else false:=by
      have:=testBit_shiftLeft4_lt8 (k:=0) (c:=c) h0 hi;simpa using this
    have h1':=testBit_shiftLeft4_lt8 (k:=1) (c:=c) h1 hi
    have h2':=testBit_shiftLeft4_lt8 (k:=2) (c:=c) h2 hi
    have h3':=testBit_shiftLeft4_lt8 (k:=3) (c:=c) h3 hi
    have h4':=testBit_shiftLeft4_lt8 (k:=4) (c:=c) h4 hi
    have h5':=testBit_shiftLeft4_lt8 (k:=5) (c:=c) h5 hi
    have h6':=testBit_shiftLeft4_lt8 (k:=6) (c:=c) h6 hi
    have h7':=testBit_shiftLeft4_lt8 (k:=7) (c:=c) h7 hi
    change (b0.testBit (4*c+i)||((Nat.shiftLeft b1 (4*1)).testBit (4*c+i) ||
      ((Nat.shiftLeft b2 (4*2)).testBit (4*c+i)||((Nat.shiftLeft b3 (4*3)).testBit (4*c+i) ||
      ((Nat.shiftLeft b4 (4*4)).testBit (4*c+i)||((Nat.shiftLeft b5 (4*5)).testBit (4*c+i) ||
      ((Nat.shiftLeft b6 (4*6)).testBit (4*c+i)||(Nat.shiftLeft b7 (4*7)).testBit (4*c+i))))))))=_
    rw [h0',h1',h2',h3',h4',h5',h6',h7']
    have hc8:c=0\/c=1\/c=2\/c=3\/c=4\/c=5\/c=6\/c=7:=by omega
    rcases hc8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [unrelab]
  · have hge3:3<=i:=by omega
    have h7f:(7:ℕ).testBit i=false:=
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide:7<2^3) (Nat.pow_le_pow_right (n:=2) (by decide) hge3))
    rw [h7f,Bool.and_false]
    have hlt8:unrelab [b0+1,b1+1,b2+1,b3+1,b4+1,b5+1,b6+1,b7+1] (c+1) - 1<2^3:=by
      have hc8:c=0\/c=1\/c=2\/c=3\/c=4\/c=5\/c=6\/c=7:=by omega
      rcases hc8 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl<;>simp [unrelab]<;>omega
    exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt8 (Nat.pow_le_pow_right (n:=2) (by decide) hge3))).symm
theorem compose24_packU4_enc8 {u0 w:List ℕ} (hu0:PermW 8 u0) (hw:PermW 8 w) :
    compose24 (packU4 (enc8 u0)) (enc8 w)=enc8 (w.map (unrelab u0)):=by
  rcases permW8_digits hw with ⟨c0,c1,c2,c3,c4,c5,c6,c7,hc0,hc1,hc2,hc3,hc4,hc5,hc6,hc7,rfl⟩
  simp only [List.map_cons,List.map_nil,enc8_eight,Nat.add_sub_cancel]
  unfold compose24
  have hsh:∀ x k,Nat.land (Nat.shiftRight x k) 28=Nat.shiftLeft ((x / 2^(k+2))%8) 2:=fun x k=>by
    apply Nat.eq_of_testBit_eq;intro i
    change ((x >>> k) &&& (7 <<< 2)).testBit i=((x / 2^(k+2)%2^3) <<< 2).testBit i
    simp only [Nat.testBit_and,Nat.testBit_shiftRight,Nat.testBit_shiftLeft,
      Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow]
    by_cases hi:2<=i
    · by_cases h3:i - 2<3
      · have h7:∀ j<3,(7:ℕ).testBit j=true:=by decide
        have heq:i - 2+(k+2)=k+i:=by omega
        simp [hi,h7 _ h3,h3,heq]
      · have hf:(7:ℕ).testBit (i - 2)=false:=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide:7<2^3) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hi,hf,h3]
    · simp [hi]
  have hsh0:∀ x,Nat.land (Nat.shiftLeft x 2) 28=Nat.shiftLeft (x%8) 2:=fun x=>by
    apply Nat.eq_of_testBit_eq;intro i
    change ((x <<< 2) &&& (7 <<< 2)).testBit i=((x%2^3) <<< 2).testBit i
    simp only [Nat.testBit_and,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
    by_cases hi:2<=i
    · by_cases h3:i - 2<3
      · have h7:∀ j<3,(7:ℕ).testBit j=true:=by decide
        simp [hi,h7 _ h3,h3]
      · have hf:(7:ℕ).testBit (i - 2)=false:=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide:7<2^3) (Nat.pow_le_pow_right (by omega) (by omega)))
        simp [hi,hf,h3]
    · simp [hi]
  simp only [hsh,hsh0]
  have ⟨hs0,hs1,hs2,hs3,hs4,hs5,hs6,hs7⟩:=pack8_div_mod0 hc0 hc1 hc2 hc3 hc4 hc5 hc6 hc7
  rw [show (19+2:ℕ)=21 by rfl,show (16+2:ℕ)=18 by rfl,show (13+2:ℕ)=15 by rfl,
      show (10+2:ℕ)=12 by rfl,show (7+2:ℕ)=9 by rfl,show (4+2:ℕ)=6 by rfl,
      show (1+2:ℕ)=3 by rfl]
  rw [hs0,hs1,hs2,hs3,hs4,hs5,hs6,hs7,
      packU4_nibble hu0 hc0,packU4_nibble hu0 hc1,packU4_nibble hu0 hc2,packU4_nibble hu0 hc3,
      packU4_nibble hu0 hc4,packU4_nibble hu0 hc5,packU4_nibble hu0 hc6,packU4_nibble hu0 hc7]
  simp only [shiftLeft_eq_mul0,Nat.add_eq,pack8];ring
theorem permW_map_unrelab {u0 w:List ℕ} (hu0:PermW 8 u0) (hw:PermW 8 w) :
    PermW 8 (w.map (unrelab u0)):=by
  have hr:∀ a∈w,1 ≤ a/\a ≤ 8:=fun a ha=>(hw.2.2 a).mp ha
  refine ⟨?_,by rw [List.length_map,hw.2.1],?_⟩
  · refine hw.1.map_on (fun a ha b hb hab=>?_)
    have ha':=hr a ha;have hb':=hr b hb
    unfold unrelab at hab
    rw [getD_eq_getElem0 _ _ (by rw [hu0.2.1];omega),getD_eq_getElem0 _ _ (by rw [hu0.2.1];omega)] at hab
    have:=(List.Nodup.getElem_inj_iff hu0.1).mp hab;omega
  · intro x;rw [List.mem_map];constructor
    · rintro ⟨a,ha,rfl⟩
      have ha':=hr a ha;unfold unrelab
      rw [getD_eq_getElem0 _ _ (by rw [hu0.2.1];omega)]
      exact (hu0.2.2 _).mp (List.getElem_mem _)
    · intro hx
      have hxm:x∈u0:=(hu0.2.2 x).mpr hx
      have hrl:=relab_range hxm;rw [hu0.2.1] at hrl
      exact ⟨relab u0 x,(hw.2.2 _).mpr hrl,unrelab_relab hxm⟩
theorem histSlots_spec:∀ n h e,e∈histSlots n h->∃ md<n,e=getSlot h md/\e≠0
  | 0,_,_,he=>by cases he
  | n+1,h,e,he=>by
    unfold histSlots at he;dsimp only at he;rw [N8Line1Local.cond_rec] at he
    cases hh0:Nat.beq h 0 with
    | true=>rw [hh0] at he;cases he
    | false =>
      rw [hh0] at he;dsimp only [Bool.cond_false] at he;rw [N8Line1Local.cond_rec] at he
      cases he0:Nat.beq (Nat.land h 0xffffffffffffffff) 0 with
      | true =>
        rw [he0] at he;dsimp only [Bool.cond_true] at he
        rcases histSlots_spec n (Nat.shiftRight h 64) e he with ⟨md,hmd,rfl,hne⟩
        refine ⟨md+1,by omega,?_,hne⟩
        unfold getSlot
        rw [show Nat.shiftLeft (md+1) 6=64+Nat.shiftLeft md 6 by rw [shiftLeft_eq_mul0,shiftLeft_eq_mul0];omega,
            shiftRight_eq_div0,shiftRight_eq_div0,shiftRight_eq_div0,Nat.pow_add,Nat.div_div_eq_div_mul]
      | false =>
        rw [he0] at he;dsimp only [Bool.cond_false] at he
        rcases List.mem_cons.mp he with rfl | htl
        · exact ⟨0,by omega,by unfold getSlot;simp,ne_of_beq_false0 he0⟩
        · rcases histSlots_spec n (Nat.shiftRight h 64) e htl with ⟨md,hmd,rfl,hne⟩
          refine ⟨md+1,by omega,?_,hne⟩
          unfold getSlot
          rw [show Nat.shiftLeft (md+1) 6=64+Nat.shiftLeft md 6 by rw [shiftLeft_eq_mul0,shiftLeft_eq_mul0];omega,
              shiftRight_eq_div0,shiftRight_eq_div0,shiftRight_eq_div0,Nat.pow_add,Nat.div_div_eq_div_mul]
theorem mem_histSlots_of_getSlot:∀ n h md,md<n->getSlot h md≠0->getSlot h md∈histSlots n h
  | 0,_,_,hmd,_=>by omega
  | n+1,h,md,hmd,hne=>by
    unfold histSlots;dsimp only;rw [N8Line1Local.cond_rec]
    cases hh0:Nat.beq h 0 with
    | true =>
      have h0:=Nat.eq_of_beq_eq_true hh0;subst h0
      simp [getSlot] at hne
    | false =>
      dsimp only [Bool.cond_false];rw [N8Line1Local.cond_rec]
      have hnext:∀ m,getSlot h (m+1)=getSlot (Nat.shiftRight h 64) m:=fun m=>by
        unfold getSlot
        rw [show Nat.shiftLeft (m+1) 6=64+Nat.shiftLeft m 6 by rw [shiftLeft_eq_mul0,shiftLeft_eq_mul0];omega,
            shiftRight_eq_div0,shiftRight_eq_div0,shiftRight_eq_div0,Nat.pow_add,Nat.div_div_eq_div_mul]
      cases he0:Nat.beq (Nat.land h 0xffffffffffffffff) 0 with
      | true =>
        dsimp only [Bool.cond_true]
        cases md with
        | zero =>
          exfalso;apply hne;unfold getSlot;simpa using Nat.eq_of_beq_eq_true he0
        | succ m =>
          rw [hnext];exact mem_histSlots_of_getSlot n _ m (by omega) (by rwa [←hnext])
      | false =>
        dsimp only [Bool.cond_false]
        cases md with
        | zero =>
          have h0:getSlot h 0=Nat.land h 0xffffffffffffffff:=by unfold getSlot;simp
          rw [h0];exact List.mem_cons_self
        | succ m =>
          rw [hnext];exact List.mem_cons_of_mem _ (mem_histSlots_of_getSlot n _ m (by omega) (by rwa [←hnext]))
theorem histDefSumF_eq:∀ n h,histDefSumF n h=histDefSumFuel n h
  | 0,_=>rfl
  | n+1,h=>by
    unfold histDefSumF histDefSumFuel;dsimp only;rw [N8Line1Local.cond_rec]
    cases hh0:Nat.beq h 0 with
    | true =>
      have h0:=Nat.eq_of_beq_eq_true hh0;subst h0
      have hfuel0:∀ k,histDefSumFuel k 0=0:=fun k=>by
        induction k with | zero=>rfl | succ k' ih=>unfold histDefSumFuel;simpa [slotDef] using ih
      dsimp only [Bool.cond_true]
      symm;exact hfuel0 (n+1)
    | false =>
      dsimp only [Bool.cond_false]
      rw [histDefSumF_eq n (Nat.shiftRight h 64)]
      simp only [Nat.add_eq];congr 1
      unfold slotDef;rw [N8Line1Local.cond_rec]
      cases he0:Nat.beq (Nat.land h 0xffffffffffffffff) 0 with
      | true=>rw [Nat.eq_of_beq_eq_true he0];rfl
      | false =>
        have hne:=ne_of_beq_false0 he0
        simp only [hne,↓reduceIte,Bool.cond_false,Nat.sub_eq]
theorem pieceTrie_memGe_insert (x len:ℕ) :
    ∀ (d k k' y len':ℕ) (t:PieceTrie),
      PieceTrie.memGe y len' d k' (PieceTrie.insert x len d k t)=true →
      PieceTrie.memGe y len' d k' t=true\/(x=y/\len'<=len)
  | 0,_,_,y,len',.empty,h=>by
    unfold PieceTrie.insert PieceTrie.memGe at h
    simp only [List.any_cons,List.any_nil,Bool.or_false,Bool.and_eq_true] at h
    exact Or.inr ⟨Nat.eq_of_beq_eq_true h.1,Nat.le_of_ble_eq_true h.2⟩
  | 0,_,_,y,len',.leaf xs,h=>by
    unfold PieceTrie.insert at h;unfold PieceTrie.memGe at h ⊢
    simp only [List.any_cons,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with ⟨h1,h2⟩ | htl
    · exact Or.inr ⟨Nat.eq_of_beq_eq_true h1,Nat.le_of_ble_eq_true h2⟩
    · exact Or.inl htl
  | 0,_,_,_,_,.node _ _,h=>Or.inl h
  | d+1,k,k',y,len',.empty,h=>by
    unfold PieceTrie.insert at h;rw [N8Line1Local.cond_rec] at h
    cases hk:Nat.beq (Nat.land k 1) 0 with
    | true =>
      rw [hk] at h;dsimp only [Bool.cond_true] at h
      unfold PieceTrie.memGe at h;rw [N8Line1Local.cond_rec] at h
      cases hk':Nat.beq (Nat.land k' 1) 0 with
      | true =>
        rw [hk'] at h;dsimp only [Bool.cond_true] at h
        rcases pieceTrie_memGe_insert x len d (Nat.shiftRight k 1) (Nat.shiftRight k' 1) y len' .empty h with h1 | h2
        · unfold PieceTrie.memGe at h1;cases h1
        · exact Or.inr h2
      | false=>rw [hk'] at h;unfold PieceTrie.memGe at h;cases h
    | false =>
      rw [hk] at h;dsimp only [Bool.cond_false] at h
      unfold PieceTrie.memGe at h;rw [N8Line1Local.cond_rec] at h
      cases hk':Nat.beq (Nat.land k' 1) 0 with
      | true=>rw [hk'] at h;unfold PieceTrie.memGe at h;cases h
      | false =>
        rw [hk'] at h;dsimp only [Bool.cond_false] at h
        rcases pieceTrie_memGe_insert x len d (Nat.shiftRight k 1) (Nat.shiftRight k' 1) y len' .empty h with h1 | h2
        · unfold PieceTrie.memGe at h1;cases h1
        · exact Or.inr h2
  | d+1,_,_,_,_,.leaf xs,h=>Or.inl h
  | d+1,k,k',y,len',.node l r,h=>by
    unfold PieceTrie.insert at h;rw [N8Line1Local.cond_rec] at h
    unfold PieceTrie.memGe;rw [N8Line1Local.cond_rec]
    cases hk:Nat.beq (Nat.land k 1) 0 with
    | true =>
      rw [hk] at h;dsimp only [Bool.cond_true] at h
      unfold PieceTrie.memGe at h;rw [N8Line1Local.cond_rec] at h
      cases hk':Nat.beq (Nat.land k' 1) 0 with
      | true =>
        rw [hk'] at h;dsimp only [Bool.cond_true] at h ⊢
        exact pieceTrie_memGe_insert x len d (Nat.shiftRight k 1) (Nat.shiftRight k' 1) y len' l h
      | false=>rw [hk'] at h;exact Or.inl h
    | false =>
      rw [hk] at h;dsimp only [Bool.cond_false] at h
      unfold PieceTrie.memGe at h;rw [N8Line1Local.cond_rec] at h
      cases hk':Nat.beq (Nat.land k' 1) 0 with
      | true=>rw [hk'] at h;exact Or.inl h
      | false =>
        rw [hk'] at h;dsimp only [Bool.cond_false] at h ⊢
        exact pieceTrie_memGe_insert x len d (Nat.shiftRight k 1) (Nat.shiftRight k' 1) y len' r h
theorem pieceTrie_memGe_addSlotPiecesGo (u4 zLim limLast y len':ℕ) :
    ∀ (m:ℕ) (t:PieceTrie),
      PieceTrie.memGe y len' 7 y (addSlotPiecesGo u4 zLim limLast m t)=true →
      PieceTrie.memGe y len' 7 y t=true ∨
      ∃ h<m,let len:=if h<zLim then 7 else if h=zLim then limLast else 0
        0<len/\compose24 u4 (idLastRevByH h len)=y/\len'<=len
  | 0,_,h=>Or.inl h
  | m+1,t,h=>by
    unfold addSlotPiecesGo at h;dsimp only at h
    rcases pieceTrie_memGe_addSlotPiecesGo u4 zLim limLast y len' m _ h with h1 | ⟨h',hh',hrest⟩
    · set len_b:=sel(Nat.blt m zLim,7,sel(Nat.beq m zLim,limLast,0))
      have hlen_eq:len_b=(if m<zLim then 7 else if m=zLim then limLast else 0):=by
        dsimp only [len_b];rw [N8Line1Local.cond_rec]
        by_cases hlt:m<zLim
        · rw [blt_eq_true_of_lt hlt];simp [hlt]
        · rw [blt_eq_false_of_le (by omega)];simp only [hlt,↓reduceIte,Bool.cond_false]
          rw [N8Line1Local.cond_rec]
          by_cases heq:m=zLim
          · rw [heq,Nat.beq_refl];simp
          · rw [beq_false_ne heq];simp [heq]
      rw [N8Line1Local.cond_rec] at h1
      cases h0:Nat.beq len_b 0 with
      | true=>rw [h0] at h1;exact Or.inl h1
      | false =>
        rw [h0] at h1;dsimp only [Bool.cond_false] at h1
        rcases pieceTrie_memGe_insert _ _ 7 _ _ y len' t h1 with h2 | ⟨hk,hle⟩
        · exact Or.inl h2
        · right;refine ⟨m,by omega,?_,?_,?_⟩
          · rw [←hlen_eq];have:=ne_of_beq_false0 h0;omega
          · rw [←hlen_eq];exact hk
          · rw [←hlen_eq];exact hle
    · exact Or.inr ⟨h',by omega,hrest⟩
theorem pieceTrie_memGe_foldl (y len':ℕ) :
    ∀ (ss:List ℕ) (t:PieceTrie),
      PieceTrie.memGe y len' 7 y (ss.foldl (fun acc e=>addSlotPieces e acc) t)=true →
      PieceTrie.memGe y len' 7 y t=true ∨
      ∃ e∈ss,∃ h<6,
        let lim:=Nat.land (Nat.shiftRight e 24) 63
        let len:=if h<lim / 8 then 7 else if h=lim / 8 then lim%8 else 0
        0<len/\compose24 (packU4 (slotU0 e)) (idLastRevByH h len)=y/\len'<=len
  | [],_,h=>Or.inl h
  | e::tl,t,h=>by
    simp only [List.foldl_cons] at h
    rcases pieceTrie_memGe_foldl y len' tl (addSlotPieces e t) h with h1 | ⟨e',he',hrest⟩
    · unfold addSlotPieces at h1;dsimp only at h1
      rcases pieceTrie_memGe_addSlotPiecesGo _ _ _ y len' 6 t h1 with h2 | ⟨h',hh',hrest⟩
      · exact Or.inl h2
      · right;refine ⟨e,List.mem_cons_self,h',hh',?_⟩
        have hshr3:Nat.shiftRight (Nat.land (Nat.shiftRight e 24) 63) 3=Nat.land (Nat.shiftRight e 24) 63 / 8:=by
          rw [shiftRight_eq_div0];rfl
        have hmod8:Nat.land (Nat.land (Nat.shiftRight e 24) 63) 7=Nat.land (Nat.shiftRight e 24) 63%8:=by
          rw [show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];rfl
        simpa only [hshr3,hmod8] using hrest
    · exact Or.inr ⟨e',List.mem_cons_of_mem e he',hrest⟩
theorem hits22_revHist_valid {i:ℕ} {hr:HitRec} {U:List (List ℕ)}
    (hi:i<22) (hget:hits22[i]?=some hr)
    (hU:∀ w∈U,PermW 8 w)
    (hcur:HistValid hr.curHist U) (hhist:HistValid hr.hist U) :
    hr.revY=0xfac688/\62<=hr.sc20/\hr.sc20<=64/\hr.dAcc<=110 ∧
    hr.dAcc=histDefSum hr.hist ∧
    HistValid hr.revHist (U.map revBlk):=by
  have hmem_hr:hr∈hits22:=List.mem_of_getElem? hget
  have hchk:=List.all_eq_true.mp hits22_rev_ok hr hmem_hr
  unfold checkOneHit at hchk;dsimp only at hchk
  simp only [Bool.and_eq_true] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hrevY_b,hsc62_b⟩,hsc64_b⟩,hd110_b⟩,hhist_hi_b⟩,hcur_hi_b⟩,hrev_hi_b⟩,hdef_b⟩,hfwd_ok⟩,hrev_ok⟩,hrevP_ok⟩
  have hrevY:hr.revY=0xfac688:=Nat.eq_of_beq_eq_true hrevY_b
  have hsc62:62<=hr.sc20:=Nat.le_of_ble_eq_true hsc62_b
  have hsc64:hr.sc20<=64:=Nat.le_of_ble_eq_true hsc64_b
  have hd110:hr.dAcc<=110:=Nat.le_of_ble_eq_true hd110_b
  have hpow5120:0<2^(80*64):=Nat.pow_pos Nat.zero_lt_two
  have hhist_lt:hr.hist<2^(80*64):=by
    have h0:=Nat.eq_of_beq_eq_true hhist_hi_b
    rw [shiftRight_eq_div0] at h0
    exact (Nat.div_eq_zero_iff_lt hpow5120).mp h0
  have hrev_lt:hr.revHist<2^(80*64):=by
    have h0:=Nat.eq_of_beq_eq_true hrev_hi_b
    rw [shiftRight_eq_div0] at h0
    exact (Nat.div_eq_zero_iff_lt hpow5120).mp h0
  have hdAcc_eq:hr.dAcc=histDefSum hr.hist:=by
    rw [histDefSum_eq_fuel 80 hr.hist hhist_lt,← histDefSumF_eq]
    exact (Nat.eq_of_beq_eq_true hdef_b).symm
  refine ⟨hrevY,hsc62,hsc64,hd110,hdAcc_eq,?_⟩
  intro md hne
  have hmd80:md<80:=by
    by_contra hge
    apply hne;unfold getSlot
    rw [shiftRight_eq_div0,shiftLeft_eq_mul0]
    have hpow:2^(80*64)<=2^(md*64):=
      Nat.pow_le_pow_right (n:=2) (by decide) (Nat.mul_le_mul_right 64 (Nat.le_of_not_lt hge))
    have hdiv:hr.revHist / 2^(md*64)=0:=Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hrev_lt hpow)
    rw [show md*2^6=md*64 from rfl,hdiv];rfl
  clear hhist_lt hrev_lt hhist_hi_b hcur_hi_b hrev_hi_b hdef_b hdAcc_eq
  set e_r:=getSlot hr.revHist md
  have he_r_mem:e_r∈histSlots 80 hr.revHist:=mem_histSlots_of_getSlot 80 hr.revHist md hmd80 hne
  have hslot_r:=List.all_eq_true.mp hrev_ok e_r he_r_mem
  simp only [Bool.and_eq_true] at hslot_r
  have hu_rP:PermW 8 (dec8 (slotU0 e_r)):=permW_dec8_of_isPerm24 hslot_r.1
  have hu_r_lt:slotU0 e_r<2^24:=by
    unfold isPerm24 at hslot_r;simp only [Bool.and_eq_true] at hslot_r;exact Nat.le_of_ble_eq_true hslot_r.1.2
  have hu_r_enc:enc8 (dec8 (slotU0 e_r))=slotU0 e_r:=enc8_dec8 hu_r_lt
  have hu_r_inv:inv32 (enc8 (dec8 (slotU0 e_r)))=Nat.shiftRight e_r 32:=by
    rw [hu_r_enc];exact Nat.eq_of_beq_eq_true hslot_r.2
  refine ⟨dec8 (slotU0 e_r),hu_rP,hu_r_inv,?_⟩
  intro h_r hb_r hh_r hhb_r hlim_r
  have hrevP:=List.all_eq_true.mp hrevP_ok e_r he_r_mem
  simp only [Bool.and_eq_true] at hrevP
  set lim_r:=Nat.land (Nat.shiftRight e_r 24) 63
  set zLim_r:=Nat.shiftRight lim_r 3
  set limLast_r:=Nat.land lim_r 7
  have hzLim_r_eq:zLim_r=lim_r / 8:=by dsimp only [zLim_r];rw [shiftRight_eq_div0];rfl
  have hlimLast_r_eq:limLast_r=lim_r%8:=by
    dsimp only [limLast_r];rw [show (7:ℕ)=2^3 - 1 by decide,land_pow_sub_one0];rfl
  have hh_r_le:h_r<=zLim_r:=by omega
  set len_r:=sel(Nat.blt h_r zLim_r,7,sel(Nat.beq h_r zLim_r,limLast_r,0))
  have hlen_r_eq:len_r=if h_r<zLim_r then 7 else limLast_r:=by
    dsimp only [len_r];rw [N8Line1Local.cond_rec]
    by_cases hlt:h_r<zLim_r
    · rw [blt_eq_true_of_lt hlt];simp [hlt]
    · rw [blt_eq_false_of_le (by omega)];simp only [hlt,↓reduceIte,Bool.cond_false]
      have heq:h_r=zLim_r:=by omega
      rw [heq,Nat.beq_refl]
  have hhb_r_lt_len:hb_r<len_r:=by rw [hlen_r_eq];split<;>omega
  have hlen_r_pos:0<len_r:=by omega
  have hlen_r_le7:len_r<=7:=by rw [hlen_r_eq];split<;>omega
  have hmem_trie:PieceTrie.memGe (compose24 (packU4 (slotU0 e_r)) (idStartByH h_r)) len_r 7
      (compose24 (packU4 (slotU0 e_r)) (idStartByH h_r))
      ((histSlots 8 hr.curHist++histSlots 80 hr.hist).foldl (fun acc e=>addSlotPieces e acc) .empty)=true:=by
    have hchk_h:sel(Nat.beq len_r 0,true,
        PieceTrie.memGe (compose24 (packU4 (slotU0 e_r)) (idStartByH h_r)) len_r 7
          (compose24 (packU4 (slotU0 e_r)) (idStartByH h_r))
          ((histSlots 8 hr.curHist++histSlots 80 hr.hist).foldl (fun acc e=>addSlotPieces e acc) .empty))=true:=by
      have hh6:h_r=0\/h_r=1\/h_r=2\/h_r=3\/h_r=4\/h_r=5:=by omega
      rcases hh6 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hrevP.1.1.1.1.1
      · exact hrevP.1.1.1.1.2
      · exact hrevP.1.1.1.2
      · exact hrevP.1.1.2
      · exact hrevP.1.2
      · exact hrevP.2
    rw [N8Line1Local.cond_rec,beq_false_ne (by omega:len_r≠0)] at hchk_h
    exact hchk_h
  rcases pieceTrie_memGe_foldl _ len_r _ .empty hmem_trie with hemp | ⟨e_f,he_f_mem,h_f,hh_f,hlen_f_pos,hcomp_eq,hlen_le⟩
  · cases hemp
  · set lim_f:=Nat.land (Nat.shiftRight e_f 24) 63
    set len_f:=if h_f<lim_f / 8 then 7 else if h_f=lim_f / 8 then lim_f%8 else 0
    have hlen_f_le7:len_f<=7:=by dsimp only [len_f];split<;>[omega;(split<;>omega)]
    have hslot_f:=List.all_eq_true.mp hfwd_ok e_f he_f_mem
    simp only [Bool.and_eq_true] at hslot_f
    have hu_fP:PermW 8 (dec8 (slotU0 e_f)):=permW_dec8_of_isPerm24 hslot_f.1
    have hu_f_lt:slotU0 e_f<2^24:=by
      unfold isPerm24 at hslot_f;simp only [Bool.and_eq_true] at hslot_f;exact Nat.le_of_ble_eq_true hslot_f.1.2
    have hu_f_enc:enc8 (dec8 (slotU0 e_f))=slotU0 e_f:=enc8_dec8 hu_f_lt
    have hu_f_inv:inv32 (enc8 (dec8 (slotU0 e_f)))=Nat.shiftRight e_f 32:=by
      rw [hu_f_enc];exact Nat.eq_of_beq_eq_true hslot_f.2
    have he_f_valid:EntValid e_f U:=by
      rcases List.mem_append.mp he_f_mem with hc | hh
      · rcases histSlots_spec 8 hr.curHist e_f hc with ⟨md_f,_,rfl,hne_f⟩
        exact hcur md_f hne_f
      · rcases histSlots_spec 80 hr.hist e_f hh with ⟨md_f,_,rfl,hne_f⟩
        exact hhist md_f hne_f
    rcases he_f_valid with ⟨u_f0,hu_f0P,hu_f0_inv,hblks_f⟩
    have hu_f_eq:u_f0=dec8 (slotU0 e_f):=inv32_enc8_inj hu_f0P hu_fP (hu_f0_inv.trans hu_f_inv.symm)
    subst hu_f_eq
    set hb_f:=len_f - 1 - hb_r
    have hhb_f_lt:hb_f<7:=by omega
    have hhb_f_lim:h_f*8+hb_f<lim_f:=by
      dsimp only [len_f] at hlen_f_pos hlen_le
      by_cases h1:h_f<lim_f / 8
      · omega
      · by_cases h2:h_f=lim_f / 8
        · simp only [h2,Nat.lt_irrefl,↓reduceIte] at hlen_f_pos hlen_le
          have hlf:len_f=lim_f%8:=by dsimp only [len_f];simp [h2]
          have:hb_f<lim_f%8:=by omega
          omega
        · simp only [h1,h2,↓reduceIte] at hlen_f_pos;omega
    rcases hblks_f h_f hb_f (by omega) hhb_f_lt hhb_f_lim with ⟨w_f,hw_fU,hw_f_enc⟩
    have hblk_id:∀ h s,s<7->blkOf (seam5 (stepZPow h pId24)) s =
        enc8 (pieceBlkW (seam5W (stepZPowW h (List.range' 1 8))) s):=fun h s hs=>by
      have hzp:=permW_stepZPowW permW8_range0 h
      rw [←enc8_range8,stepZPow_enc8 permW8_range0 h,seam5_enc8 hzp,blkOf_enc8 (permW_seam5W hzp) hs]
    set u_f:=dec8 (slotU0 e_f)
    set u_r:=dec8 (slotU0 e_r)
    set p_f:=(seam5W (stepZPowW h_f (List.range' 1 8))).map (unrelab u_f)
    set p_r:=(seam5W (stepZPowW h_r (List.range' 1 8))).map (unrelab u_r)
    have hp_f_id:=permW_seam5W (permW_stepZPowW permW8_range0 h_f)
    have hp_r_id:=permW_seam5W (permW_stepZPowW permW8_range0 h_r)
    have hp_fP:PermW 8 p_f:=permW_map_unrelab hu_fP hp_f_id
    have hp_rP:PermW 8 p_r:=permW_map_unrelab hu_rP hp_r_id
    have hw_f_eq:w_f=pieceBlkW p_f hb_f:=by
      rw [hblk_id h_f hb_f hhb_f_lt] at hw_f_enc
      have hrel_eq:=enc8_inj (hu_fP.map_relab (hU w_f hw_fU)) (permW_pieceBlkW hp_f_id hhb_f_lt) hw_f_enc
      have hmap_u:=congrArg (List.map (unrelab u_f)) hrel_eq
      rw [map_unrelab_relab (fun a ha=>(hu_fP.2.2 a).mpr ((hU w_f hw_fU).2.2 a |>.mp ha)),
          map_pieceBlkW _ _ hp_f_id.2.1 hb_f hhb_f_lt] at hmap_u
      exact hmap_u
    have hmatch_p:revBlk (pieceBlkW p_f (len_f - 1))=p_r:=by
      rw [←hu_f_enc,← hu_r_enc,
          idLastRevByH_eq h_f hh_f len_f hlen_f_pos hlen_f_le7,
          idStartByH_eq h_r (by omega),
          hblk_id h_f (len_f - 1) (by omega),
          hblk_id h_r 0 (by omega),
          revBlk24_enc8 (permW_pieceBlkW hp_f_id (by omega)),
          compose24_packU4_enc8 hu_fP (permW_revBlk (permW_pieceBlkW hp_f_id (by omega))),
          compose24_packU4_enc8 hu_rP (permW_pieceBlkW hp_r_id (by omega))] at hcomp_eq
      have hweq:=enc8_inj (permW_map_unrelab hu_fP (permW_revBlk (permW_pieceBlkW hp_f_id (by omega))))
        (permW_map_unrelab hu_rP (permW_pieceBlkW hp_r_id (by omega))) hcomp_eq
      rw [map_revBlk,map_pieceBlkW _ _ hp_f_id.2.1 (len_f - 1) (by omega)] at hweq
      simpa [pieceBlkW] using hweq
    refine ⟨revBlk w_f,List.mem_map.mpr ⟨w_f,hw_fU,rfl⟩,?_⟩
    have hrev_wf:revBlk w_f=pieceBlkW p_r hb_r:=by
      rw [hw_f_eq,← hmatch_p,revBlk_pieceBlkW hp_fP.2.1 hlen_f_le7 hb_r (by omega)]
    rw [hrev_wf,hblk_id h_r hb_r hhb_r]
    congr 1
    rw [map_pieceBlkW _ _ hp_rP.2.1 hb_r hhb_r]
    congr 1
    dsimp only [p_r];rw [List.map_map]
    conv_rhs=>rw [←List.map_id (seam5W (stepZPowW h_r (List.range' 1 8)))]
    apply List.map_congr_left
    intro a ha;dsimp only [Function.comp_def]
    have ha':=(hp_r_id.2.2 a).mp ha
    unfold unrelab relab
    rw [getD_eq_getElem0 _ _ (by rw [hu_rP.2.1];omega),hu_rP.1.idxOf_getElem (a - 1) (by rw [hu_rP.2.1];omega)]
    dsimp only [id];omega
def BwViol (sc20 dAcc:ℕ):Prop:=
  77<=sc20\/(105<=dAcc/\75<=sc20)\/(111<=dAcc/\74<=sc20)
inductive BwChain:List ℕ->List (List ℕ)->ℕ->ℕ->ℕ->ℕ->ℕ->List (List (List ℕ))->Prop where
  | done {y U sc20 dAcc zrun started} :
      sc20<128->BwViol sc20 dAcc →
      BwChain y U sc20 dAcc 0 zrun started []
  | step0 {y U sc20 dAcc f zrun started ek P rest} :
      sc20<128->ek<6 →
      P=pieceWords (seam8W y ek) 7 →
      (∀ w∈P,∀ u∈U,¬ u ~r w) →
      List.Pairwise (fun a b=>¬ a ~r b) P →
      (1<=zrun->ek=5)->f≠1->zrun<5 →
      BwChain ((pieceBlkW (seam8W y ek) 6).rotate 7) (U++P) (sc20+4) dAcc 0 (zrun+1) started rest →
      BwChain y U sc20 dAcc f zrun started (P::rest)
  | stepPos {y U sc20 dAcc f zrun started ek d P rest} :
      sc20<128->ek<6->1<=d->d<=6 →
      P=pieceWords (seam8W y ek) (7 - d) →
      (∀ w∈P,∀ u∈U,¬ u ~r w) →
      List.Pairwise (fun a b=>¬ a ~r b) P →
      (f=0->started=1->(if zrun=5 then 38 else if zrun=4 then 34 else 32)<=sc20/\(d=1->41<=sc20+4)) →
      (if d=1 then 27 else if d=2 then 36 else if d=3 then 45 else if d=4 then 54 else if d=5 then 63 else 72)<=sc20+4 →
      BwChain ((pieceBlkW (seam8W y ek) (6 - d)).rotate 7) (U++P) (sc20+4 - 9*d) (dAcc+d)
        (if f=0 then (if 2<=d then 2 else 1) else (if 2<=d then 2 else f))
        0 1 rest →
      BwChain y U sc20 dAcc f zrun started (P::rest)
theorem bwChain_sc20_lt {y U sc20 dAcc f zrun started Ps}
    (h:BwChain y U sc20 dAcc f zrun started Ps):sc20<128:=by
  cases h with
  | done h128=>exact h128
  | step0 h128=>exact h128
  | stepPos h128=>exact h128
theorem bwChain_to_locChain {y U sc20 dAcc f zrun Ps}
    (h11:11<=sc20)
    (h:BwChain y U sc20 dAcc f zrun 1 Ps):LocChain 62 y U (sc20 - 3) f zrun Ps:=by
  generalize hst:(1:ℕ)=st at h
  induction h with
  | done _ hv =>
    refine LocChain.done ?_
    unfold BwViol at hv;omega
  | @step0 y U sc20 dAcc f zrun started ek P rest _ hek hP hnew hpw hs5 hf1 hz5 _ ih =>
    subst hst
    have h4:sc20 - 3+4=sc20+4 - 3:=by omega
    exact LocChain.step0 hek hP hnew hpw hs5 hf1 hz5 (h4▸ih (by omega) rfl)
  | @stepPos y U sc20 dAcc f zrun started ek d P rest _ hek hd1 hd6 hP hnew hpw hf0 hbd _ ih =>
    subst hst
    have hcost:9*d+minNscM1 d<(sc20 - 3)+4:=by
      have hd_c:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
      rcases hd_c with rfl | rfl | rfl | rfl | rfl | rfl
      · have:minNscM1 1=12:=rfl;simp only [↓reduceIte] at hbd;omega
      · have:minNscM1 2=12:=rfl;simp only [show (2:ℕ)≠1 by omega,↓reduceIte] at hbd;omega
      · have:minNscM1 3=12:=rfl;simp only [show (3:ℕ)≠1 by omega,show (3:ℕ)≠2 by omega,↓reduceIte] at hbd;omega
      · have:minNscM1 4=12:=rfl;simp only [show (4:ℕ)≠1 by omega,show (4:ℕ)≠2 by omega,show (4:ℕ)≠3 by omega,↓reduceIte] at hbd;omega
      · have:minNscM1 5=8:=rfl;simp only [show (5:ℕ)≠1 by omega,show (5:ℕ)≠2 by omega,show (5:ℕ)≠3 by omega,show (5:ℕ)≠4 by omega,↓reduceIte] at hbd;omega
      · have:minNscM1 6=8:=rfl;simp only [show (6:ℕ)≠1 by omega,show (6:ℕ)≠2 by omega,show (6:ℕ)≠3 by omega,show (6:ℕ)≠4 by omega,show (6:ℕ)≠5 by omega,↓reduceIte] at hbd;omega
    have hnsc18:18<=sc20+4 - 9*d:=by
      have hd_c:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
      rcases hd_c with rfl | rfl | rfl | rfl | rfl | rfl<;>(split_ifs at hbd<;>omega)
    have hnsc_sub:(sc20 - 3)+4 - 9*d=sc20+4 - 9*d - 3:=by omega
    refine LocChain.stepPos hek (by omega) hd6 hP hnew hpw hcost ?_ ?_
    · intro hfz;rcases hf0 hfz rfl with ⟨hza,hd1c⟩
      refine ⟨by split_ifs at hza ⊢<;>omega,fun hd1eq=>by have:=hd1c hd1eq;omega⟩
    · rw [hnsc_sub];exact ih (by omega) rfl
theorem bwChain_drop_macro {y U sc20 dAcc z d rest}
    (hy:PermW 8 y) (hz1:1<=z) (hz4:z<=4) (hd:d=2\/d=3)
    (h:BwChain y U sc20 dAcc 2 0 1 (macroPieces y z d++rest)) :
    (if z=4 then 34 else 32)<=sc20+4*z ∧
    (if d=2 then 32 else 41)<=sc20+4*z ∧
    (∀ j<z,BwChain (stepZPowW j y) (U++zeroChainWords y j) (sc20+4*j) dAcc (if j=0 then 2 else 0) j 1
      (pieceWords (seam5W (stepZPowW j y)) 7::((List.range (z - j - 1)).map (fun i=>pieceWords (seam5W (stepZPowW (j+1+i) y)) 7)++pieceWords (seam5W (stepZPowW z y)) (7 - d)::rest))) ∧
    BwChain (stepZPowW z y) (U++zeroChainWords y z) (sc20+4*z) dAcc 0 z 1
      (pieceWords (seam5W (stepZPowW z y)) (7 - d)::rest) ∧
    BwChain (stepZ_D_W z d y) (U++macroWords y z d) (sc20+4*z+4 - 9*d) (dAcc+d) 2 0 1 rest:=by
  have hdropZ:∀ (k:ℕ) (z0:ℕ) (tl:List (List (List ℕ))),
      z0+k=z →
      BwChain (stepZPowW z0 y) (U++zeroChainWords y z0) (sc20+4*z0) dAcc (if z0=0 then 2 else 0) z0 1
        ((List.range k).map (fun i=>pieceWords (seam5W (stepZPowW (z0+i) y)) 7)++tl) →
      (∀ j,z0 ≤ j->j<z →
        BwChain (stepZPowW j y) (U++zeroChainWords y j) (sc20+4*j) dAcc (if j=0 then 2 else 0) j 1
          (pieceWords (seam5W (stepZPowW j y)) 7::((List.range (z - j - 1)).map (fun i=>pieceWords (seam5W (stepZPowW (j+1+i) y)) 7)++tl))) ∧
      BwChain (stepZPowW z y) (U++zeroChainWords y z) (sc20+4*z) dAcc 0 z 1 tl:=by
    intro k;induction k with
    | zero =>
      intro z0 tl hzk hb
      have hz0:z0=z:=by omega
      subst z0
      simp only [List.range_zero,List.map_nil,List.nil_append,show z≠0 by omega,↓reduceIte] at hb
      exact ⟨fun _ h1 h2=>by omega,hb⟩
    | succ k' ih =>
      intro z0 tl hzk hb
      rw [range_succ_cons,List.map_cons,List.cons_append,Nat.add_zero] at hb
      have hcur:BwChain (stepZPowW z0 y) (U++zeroChainWords y z0) (sc20+4*z0) dAcc (if z0=0 then 2 else 0) z0 1
          (pieceWords (seam5W (stepZPowW z0 y)) 7::((List.range (z - z0 - 1)).map (fun i=>pieceWords (seam5W (stepZPowW (z0+1+i) y)) 7)++tl)):=by
        have hmap_eq:(List.range k').map (fun i=>pieceWords (seam5W (stepZPowW (z0+(i+1)) y)) 7) =
            (List.range (z - z0 - 1)).map (fun i=>pieceWords (seam5W (stepZPowW (z0+1+i) y)) 7):=by
          rw [show z - z0 - 1=k' by omega]
          apply List.map_congr_left;intro i _;rw [show z0+(i+1)=z0+1+i by omega]
        simpa only [List.map_map,Function.comp_def,hmap_eq] using hb
      generalize hfz_def:(if z0=0 then 2 else 0)=fz at hb
      cases hb with
      | @stepPos _ _ _ _ _ _ _ ek' d' _ _ _ _ hd1' _ hP' =>
        have hlen:=congrArg List.length hP';simp [pieceWords] at hlen;omega
      | @step0 _ _ _ _ _ _ _ ek' _ _ _ hek' hP' _ _ _ _ _ hnext =>
        have hek5:ek'=5:=by
          have hhd:seam8W (stepZPowW z0 y) 5=seam8W (stepZPowW z0 y) ek':=by
            have h1:=congrArg (fun l:List (List ℕ)=>l.headD []) hP'
            change (pieceWords (seam8W (stepZPowW z0 y) 5) 7).headD []=(pieceWords (seam8W (stepZPowW z0 y) ek') 7).headD [] at h1
            have hpw_hd:∀ p,(pieceWords p 7).headD []=p:=fun _=>rfl
            rwa [hpw_hd,hpw_hd] at h1
          exact (seam8W_inj (permW_stepZPowW hy z0) (by omega) hek' hhd).symm
        subst hek5
        have hzc_succ:zeroChainWords y (z0+1)=zeroChainWords y z0++pieceWords (seam5W (stepZPowW z0 y)) 7:=by
          unfold zeroChainWords;rw [List.range_succ,List.map_append,List.map_singleton,List.flatten_append,List.flatten_singleton]
        have hstep1:stepZ1W (stepZPowW z0 y)=stepZPowW (z0+1) y:=by
          have:∀ n (w:List ℕ),stepZ1W (stepZPowW n w)=stepZPowW (n+1) w:=fun n=>by
            induction n with | zero=>intro w;rfl | succ n' ihn=>intro w;exact ihn (stepZ1W w)
          exact this z0 y
        have hmap_eq:(List.range k').map (fun i=>pieceWords (seam5W (stepZPowW (z0+(i+1)) y)) 7) =
            (List.range k').map (fun i=>pieceWords (seam5W (stepZPowW (z0+1+i) y)) 7):=by
          apply List.map_congr_left;intro i _;rw [show z0+(i+1)=z0+1+i by omega]
        have hnext':BwChain (stepZPowW (z0+1) y) (U++zeroChainWords y (z0+1)) (sc20+4*(z0+1)) dAcc
            (if z0+1=0 then 2 else 0) (z0+1) 1
            ((List.range k').map (fun i=>pieceWords (seam5W (stepZPowW (z0+1+i) y)) 7)++tl):=by
          rw [hzc_succ,← List.append_assoc,show sc20+4*(z0+1)=sc20+4*z0+4 by omega,
              show (if z0+1=0 then 2 else 0)=0 by simp,← hmap_eq]
          have hgl:(pieceBlkW (seam8W (stepZPowW z0 y) 5) 6).rotate 7=stepZPowW (z0+1) y:=hstep1
          rw [←hgl]
          simpa only [List.map_map,Function.comp_def] using hnext
        rcases ih (z0+1) tl (by omega) hnext' with ⟨hall,hend⟩
        refine ⟨fun j hj1 hj2=>?_,hend⟩
        by_cases hjz0:j=z0
        · subst hjz0;exact hcur
        · exact hall j (by omega) hj2
  rcases hdropZ z 0 (pieceWords (seam5W (stepZPowW z y)) (7 - d)::rest) (by omega)
      (by simpa [macroPieces,zeroChainPieces,zeroChainWords,stepZPowW] using h) with ⟨hall,hzEnd⟩
  have hze_lt:=bwChain_sc20_lt hzEnd
  cases hzEnd with
  | @step0 _ _ _ _ _ _ _ _ _ _ _ _ hP' =>
    have hlen:=congrArg List.length hP';simp [pieceWords] at hlen;omega
  | @stepPos _ _ _ _ _ _ _ ek' d' _ _ _ hek' hd1' hd6' hP' hnewP hpwP hf0 hbd hnext =>
    have hd_eq:d'=d:=by
      have hlen:=congrArg List.length hP';simp [pieceWords] at hlen;omega
    subst d'
    have hek5:ek'=5:=by
      have hhd:seam8W (stepZPowW z y) 5=seam8W (stepZPowW z y) ek':=by
        have h1':=congrArg (fun l:List (List ℕ)=>l.headD []) hP'
        change (pieceWords (seam8W (stepZPowW z y) 5) (7 - d)).headD []=(pieceWords (seam8W (stepZPowW z y) ek') (7 - d)).headD [] at h1'
        have hpw_hd:∀ p k,0<k->(pieceWords p k).headD []=p:=fun p k hk=>by
          cases k with | zero=>omega | succ m=>rw [pieceWords,range_succ_cons];rfl
        rwa [hpw_hd _ _ (by omega),hpw_hd _ _ (by omega)] at h1'
      exact (seam8W_inj (permW_stepZPowW hy z) (by omega) hek' hhd).symm
    subst hek5
    have hokP:(if z=4 then 34 else 32)<=sc20+4*z:=by
      have:=(hf0 rfl rfl).1;split_ifs at this ⊢<;>omega
    have hcost:(if d=2 then 32 else 41)<=sc20+4*z:=by
      rcases hd with rfl | rfl<;>(split_ifs at hbd ⊢<;>omega)
    have hnf2:(if (0:ℕ)=0 then (if 2<=d then 2 else 1) else (if 2<=d then 2 else 0))=2:=by
      rcases hd with rfl | rfl<;>rfl
    rw [hnf2] at hnext
    exact ⟨hokP,hcost,fun j hj=>hall j (Nat.zero_le j) hj,
      BwChain.stepPos hze_lt hek' hd1' hd6' hP' hnewP hpwP hf0 hbd (by rwa [hnf2]),
      by simpa [stepZ_D_W,macroWords,seam5W,List.append_assoc] using hnext⟩
theorem bwFastMode_decompose {pz pd sc20 dAcc:ℕ} {y:List ℕ} {U:List (List ℕ)} {Ps:List (List (List ℕ))}
    (hpz:pz<=4) (hpd1:1<=pd) (hpd6:pd<=6)
    (h18:18<=sc20) (hsc:sc20 - 3<fastMax (pz*6+(pd - 1)))
    (hy:PermW 8 y) (hU:∀ u∈U,PermW 8 u)
    (hseed:SeedMatch pz pd 0 y U)
    (hbw:BwChain y U sc20 dAcc 2 0 1 Ps) :
    ∃ z,∃ d,∃ rest:List (List (List ℕ)),1 ≤ z/\z ≤ 4/\(d=2\/d=3) ∧
      (∀ w∈macroWords y z d,∀ u∈U,¬ u ~r w) ∧
      List.Pairwise (fun a b=>¬ a ~r b) (macroWords y z d) ∧
      Nat.land (Nat.land (Nat.shiftRight fsBwLut8 (Nat.shiftLeft (Nat.add (Nat.shiftLeft (pz*6+(pd - 1)) 6) (sc20 - 16)) 3)) 255)
        (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))≠0 ∧
      Ps=macroPieces y z d++rest ∧
      BwChain (stepZ_D_W z d y) (U++macroWords y z d) (sc20+4*z+4 - 9*d) (dAcc+d) 2 0 1 rest:=by
  have hloc:=bwChain_to_locChain (by omega) hbw
  rcases fastMode_decompose hpz hpd1 hpd6 hsc hy hU hseed (locChain_weaken (by omega) hloc) with
    ⟨z,d,rest,hz1,hz4,hd,hnew,hpw,_,hPs,_⟩
  subst hPs
  rcases bwChain_drop_macro hy hz1 hz4 hd hbw with ⟨hokP,hcost,hallZ,hzEnd,hnext⟩
  set idx:=pz*6+(pd - 1)
  have hidx:idx<30:=by omega
  have hfm27:=fastMax_le_27 hidx
  have hseedZ:∀ j ≤ z,SeedMatch pz pd j (stepZPowW j y) (U++zeroChainWords y j):=by
    intro j;induction j with
    | zero=>intro _;simpa [stepZPowW,zeroChainWords] using hseed
    | succ j' ih =>
      intro hj
      have hzc_succ:zeroChainWords y (j'+1)=zeroChainWords y j'++pieceWords (seam5W (stepZPowW j' y)) 7:=by
        unfold zeroChainWords;rw [List.range_succ,List.map_append,List.map_singleton,List.flatten_append,List.flatten_singleton]
      have hstep1:stepZ1W (stepZPowW j' y)=stepZPowW (j'+1) y:=by
        have:∀ n (w:List ℕ),stepZ1W (stepZPowW n w)=stepZPowW (n+1) w:=fun n=>by
          induction n with | zero=>intro w;rfl | succ n' ihn=>intro w;exact ihn (stepZ1W w)
        exact this j' y
      have hUj':∀ u∈U++zeroChainWords y j',PermW 8 u:=by
        intro u hu;rcases List.mem_append.mp hu with h | h
        · exact hU u h
        · rcases List.mem_flatten.mp h with ⟨L,hL,huL⟩
          rcases List.mem_map.mp hL with ⟨m,_,rfl⟩
          rcases List.mem_map.mp huL with ⟨s,hs,rfl⟩
          exact permW_pieceBlkW (permW_seam5W (permW_stepZPowW hy m)) (List.mem_range.mp hs)
      have hpw_j:=hpw
      have hnew_j:∀ w∈pieceWords (seam5W (stepZPowW j' y)) 7,∀ u∈U++zeroChainWords y j',¬ u ~r w:=by
        intro w hw u hu
        have hwm:w∈macroWords y z d:=List.mem_append_left _ (List.mem_flatten.mpr
          ⟨_,List.mem_map.mpr ⟨j',List.mem_range.mpr (by omega),rfl⟩,hw⟩)
        rcases List.mem_append.mp hu with huU | huZ
        · exact hnew w hwm u huU
        · -- u is in zeroChainWords y j' and w is in piece j',which appear in that order in zeroChainWords y z!
          have hsplit:zeroChainWords y z=zeroChainWords y j'++pieceWords (seam5W (stepZPowW j' y)) 7 ++
              ((List.range (z - j' - 1)).map (fun i=>pieceWords (seam5W (stepZPowW (j'+1+i) y)) 7)).flatten:=by
            unfold zeroChainWords
            have hr:List.range z=List.range j'++[j']++(List.range (z - j' - 1)).map (fun i=>j'+1+i):=by
              have h1:z=j'+1+(z - j' - 1):=by omega
              conv_lhs=>rw [h1,List.range_add,List.range_succ]
            rw [hr,List.map_append,List.map_append,List.flatten_append,List.flatten_append,
                List.map_singleton,List.flatten_singleton,List.map_map];rfl
          have hpwZ:=(List.pairwise_append.mp hpw_j).1
          rw [hsplit,List.pairwise_append,List.pairwise_append] at hpwZ
          exact hpwZ.1.2.2 u huZ w hw
      have hpw_piece:List.Pairwise (fun a b=>¬ a ~r b) (pieceWords (seam5W (stepZPowW j' y)) 7):=by
        have hsplit:zeroChainWords y z=zeroChainWords y j'++pieceWords (seam5W (stepZPowW j' y)) 7 ++
            ((List.range (z - j' - 1)).map (fun i=>pieceWords (seam5W (stepZPowW (j'+1+i) y)) 7)).flatten:=by
          unfold zeroChainWords
          have hr:List.range z=List.range j'++[j']++(List.range (z - j' - 1)).map (fun i=>j'+1+i):=by
            have h1:z=j'+1+(z - j' - 1):=by omega
            conv_lhs=>rw [h1,List.range_add,List.range_succ]
          rw [hr,List.map_append,List.map_append,List.flatten_append,List.flatten_append,
              List.map_singleton,List.flatten_singleton,List.map_map];rfl
        have hpwZ:=(List.pairwise_append.mp hpw_j).1
        rw [hsplit,List.pairwise_append,List.pairwise_append] at hpwZ
        exact hpwZ.1.2.1
      rw [←hstep1,hzc_succ,← List.append_assoc]
      exact seedMatch_stepZ (permW_stepZPowW hy j') hUj' (ih (by omega)) hnew_j hpw_piece
  have hU_zc:∀ j,∀ u∈U++zeroChainWords y j,PermW 8 u:=fun j u hu=>by
    rcases List.mem_append.mp hu with h | h
    · exact hU u h
    · rcases List.mem_flatten.mp h with ⟨L,hL,huL⟩
      rcases List.mem_map.mp hL with ⟨m,_,rfl⟩
      rcases List.mem_map.mp huL with ⟨s,hs,rfl⟩
      exact permW_pieceBlkW (permW_seam5W (permW_stepZPowW hy m)) (List.mem_range.mp hs)
  have ht0:∀ j<z,Nat.land (Nat.shiftRight (fastPack idx) (7+21*j)) 127 ≤ (sc20 - 16+16)+4*j - 3:=by
    intro j hj
    have hloc_j:=bwChain_to_locChain (by omega) (hallZ j hj)
    have hthr:=locMinPack_sound hpz hpd1 hpd6 (by omega:j<=4) (by omega:5<6) (by omega:0<=6)
      ⟨fun h=>by simp [h],fun h=>by simp [show j≠0 by omega]⟩
      (permW_stepZPowW hy j) (hU_zc j) (hseedZ j (by omega)) hloc_j rfl
    have hfp:=(fastPack_props hpz hpd1 hpd6 (by omega:j<=4)).1
    rw [hfp];exact le_trans hthr (by omega)
  have htd:Nat.land (Nat.shiftRight (fastPack idx) (7+21*z+(if d=2 then 7 else 14))) 127<=(sc20 - 16+16)+4*z - 3:=by
    have hloc_z:=bwChain_to_locChain (by omega) hzEnd
    have hthr:=locMinPack_sound hpz hpd1 hpd6 hz4 (by omega:5<6) (by omega:d<=6)
      ⟨fun h=>by omega,fun _=>rfl⟩
      (permW_stepZPowW hy z) (hU_zc z) (hseedZ z (Nat.le_refl z)) hloc_z rfl
    have ⟨_,hfp2,hfp3,_⟩:=fastPack_props hpz hpd1 hpd6 hz4
    rcases hd with rfl | rfl
    · simp only [↓reduceIte];rw [hfp2];exact le_trans hthr (by omega)
    · simp only [show (3:ℕ)≠2 by omega,↓reduceIte];rw [hfp3];exact le_trans hthr (by omega)
  have hbit:=expectedFsBw8_bit_set hz1 hz4 hd ht0 (by omega) (by omega) htd
  refine ⟨z,d,rest,hz1,hz4,hd,hnew,hpw,?_,rfl,hnext⟩
  rw [fsBwLut8_eq hidx (by omega:sc20 - 16<55)]
  exact hbit
theorem bwRuleMask_lt_128 (sc20 f zrun started:ℕ) :
    bwRuleMask sc20 f zrun started<128:=by
  unfold bwRuleMask;simp only [N8Line1Local.cond_rec]
  exact bif_lt_128
    (lor_lt_128 (bif_lt_128 (by omega) (bif_lt_128 (by omega) (by omega)))
      (lor_lt_128 (bif_lt_128 (by omega) (by omega))
        (lor_lt_128 (bif_lt_128 (by omega) (by omega))
          (lor_lt_128 (bif_lt_128 (by omega) (by omega))
            (lor_lt_128 (bif_lt_128 (by omega) (by omega))
              (lor_lt_128 (bif_lt_128 (by omega) (by omega)) (bif_lt_128 (by omega) (by omega))))))))
    (bif_lt_128 (by omega) (bif_lt_128 (by omega) (by omega)))
theorem slowBwM42_eq_true {sc20 f zrun pz pd s5z started:ℕ}
    (huse:(Nat.beq started 1&&Nat.beq s5z 1&&Nat.ble 1 pd&&Nat.ble pd 6 &&
      Nat.ble zrun 4&&Nat.ble 11 sc20&&Nat.ble sc20 64)=true) :
    slowBwM42 sc20 f zrun pz pd s5z started =
      let pzC:=sel(Nat.ble pz 4,pz,4)
      let fc:=sel(Nat.beq zrun 0,sel(Nat.beq f 2,1,0),Nat.add zrun 1)
      bwSmProbe (Nat.add (Nat.shiftLeft (Nat.add (Nat.mul 6 (Nat.add (Nat.mul 6 pzC) (Nat.sub pd 1))) fc) 6) (Nat.sub sc20 11)):=by
  unfold slowBwM42;dsimp only;rw [N8Line1Local.cond_rec,huse];rfl
theorem slowBwM42_eq_false_0 {sc20 f zrun pz pd s5z started:ℕ}
    (huse:(Nat.beq started 1&&Nat.beq s5z 1&&Nat.ble 1 pd&&Nat.ble pd 6 &&
      Nat.ble zrun 4&&Nat.ble 11 sc20&&Nat.ble sc20 64)=false)
    (hz1:Nat.ble 1 zrun=false) :
    slowBwM42 sc20 f zrun pz pd s5z started =
      Nat.mul (bwRuleMask sc20 f zrun started) 0x810204081:=by
  unfold slowBwM42;dsimp only;rw [N8Line1Local.cond_rec,huse,Bool.cond_false,N8Line1Local.cond_rec,hz1,Bool.cond_false]
theorem slowBwM42_eq_false_1 {sc20 f zrun pz pd s5z started:ℕ}
    (huse:(Nat.beq started 1&&Nat.beq s5z 1&&Nat.ble 1 pd&&Nat.ble pd 6 &&
      Nat.ble zrun 4&&Nat.ble 11 sc20&&Nat.ble sc20 64)=false)
    (hz1:Nat.ble 1 zrun=true) :
    slowBwM42 sc20 f zrun pz pd s5z started =
      Nat.land (Nat.mul (bwRuleMask sc20 f zrun started) 0x810204081) 0x3ffefdfbf7e:=by
  unfold slowBwM42;dsimp only;rw [N8Line1Local.cond_rec,huse,Bool.cond_false,N8Line1Local.cond_rec,hz1,Bool.cond_true]
theorem slowBwM42_bit_set {sc20 f zrun pz pd s5z started ek d:ℕ}
    {y:List ℕ} {U:List (List ℕ)} {P:List (List ℕ)} {rest:List (List (List ℕ))}
    (hst:started<=1) (hs5:s5z<=1) (hpz:pz<=4) (hpd:pd<=6)
    (hek:ek<6) (hd:d<=6)
    (hz_ek:d=0->1<=zrun->ek=5)
    (hrm:Nat.land (bwRuleMask sc20 f zrun started) (Nat.shiftLeft 1 d)≠0)
    (hy:PermW 8 y) (hU:∀ u∈U,PermW 8 u)
    (h11:11<=sc20)
    (hloc_info:started=1->s5z=1->1<=pd->zrun<=4 →
      ((zrun=0->f=1\/f=2)/\(1<=zrun->f=0)) ∧
      SeedMatch pz pd zrun y U ∧
      LocChain 62 y U (sc20 - 3) f zrun (P::rest) ∧
      P=pieceWords (seam8W y ek) (7 - d)) :
    Nat.land (Nat.land (Nat.shiftRight (slowBwM42 sc20 f zrun pz pd s5z started) (Nat.mul 7 ek)) 127)
      (Nat.shiftLeft 1 d)≠0:=by
  cases huse:(Nat.beq started 1&&Nat.beq s5z 1&&Nat.ble 1 pd&&Nat.ble pd 6 &&
      Nat.ble zrun 4&&Nat.ble 11 sc20&&Nat.ble sc20 64) with
  | false =>
    cases hz1:Nat.ble 1 zrun with
    | false =>
      rw [slowBwM42_eq_false_0 huse hz1,mul_rep6_ek_extract (bwRuleMask_lt_128 _ _ _ _) hek]
      exact hrm
    | true =>
      rw [slowBwM42_eq_false_1 huse hz1]
      exact rep6_zrun_bit_set (bwRuleMask_lt_128 _ _ _ _) hek hd hrm (fun hd0=>hz_ek hd0 (Nat.le_of_ble_eq_true hz1))
  | true =>
    rw [slowBwM42_eq_true huse];dsimp only
    simp only [Bool.and_eq_true] at huse
    have hst1:started=1:=Nat.eq_of_beq_eq_true huse.1.1.1.1.1.1
    have hs51:s5z=1:=Nat.eq_of_beq_eq_true huse.1.1.1.1.1.2
    have hpd1:1<=pd:=Nat.le_of_ble_eq_true huse.1.1.1.1.2
    have hz4:zrun<=4:=Nat.le_of_ble_eq_true huse.1.1.2
    have hsc64:sc20<=64:=Nat.le_of_ble_eq_true huse.2
    subst hst1;subst hs51
    rcases hloc_info rfl rfl hpd1 hz4 with ⟨hf_rel,hseed,hloc,hP⟩
    have hpzC:sel(Nat.ble pz 4,pz,4)=pz:=by rw [N8Line1Local.cond_rec,Nat.ble_eq.mpr hpz];rfl
    rw [hpzC]
    have hidx_lt:pz*6+(pd - 1)<30:=by omega
    set fc:=sel(Nat.beq zrun 0,sel(Nat.beq f 2,1,0),Nat.add zrun 1)
    have hfc_lt:fc<6:=by
      dsimp only [fc];rw [N8Line1Local.cond_rec]
      by_cases hz0:zrun=0
      · rw [hz0,Nat.beq_refl];dsimp only [Bool.cond_true];rw [N8Line1Local.cond_rec]
        cases Nat.beq f 2<;>simp
      · rw [beq_false_ne hz0];dsimp only [Bool.cond_false];simp only [Nat.add_eq];omega
    have hidx_eq:Nat.add (Nat.mul 6 pz) (Nat.sub pd 1)=pz*6+(pd - 1):=by
      simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq];omega
    rw [hidx_eq]
    rw [bwSmProbe_eq hidx_lt hfc_lt h11 hsc64]
    have hthr:=locMinPack_sound hpz hpd1 hpd hz4 hek hd
      ⟨fun h=>by rcases hf_rel.1 h with rfl | rfl<;>omega,hf_rel.2⟩ hy hU hseed hloc hP
    exact expectedSmBw_bit_set hpz hpd1 hpd hz4 hf_rel hek hd hz_ek hrm hthr
def yInitBw:List ℕ:=[8,7,2,1,6,5,4,3]
theorem yInitBw_props :
    PermW 8 yInitBw ∧
    stepZPowW 2 yInitBw=[8,7,6,5,4,3,2,1] ∧
    enc8 (stepZPowW 2 yInitBw)=0xfac688 ∧
    (∀ w∈zeroChainWords yInitBw 2,w∈(zeroChainWords yInit02 2).map revBlk):=by
  refine ⟨⟨by decide,rfl,fun a=>by
      change a∈[8,7,2,1,6,5,4,3]<->1<=a/\a<=8
      simp only [List.mem_cons,List.not_mem_nil,or_false];omega⟩,
    rfl,by decide,by decide⟩
structure BwSlowInv (sst yEnc curY0 curHist hist:ℕ)
    (sc20 dAcc f zrun pz pd s5z started curLen:ℕ)
    (y:List ℕ) (U:List (List ℕ)):Prop where
  hsst:sst=packSlowSt sc20 dAcc f 0 zrun pz pd s5z started curLen 0
  hyEnc:yEnc=enc8 y
  hyP:PermW 8 y
  hUP:∀ u∈U,PermW 8 u
  hsc18:18<=sc20
  hsc128:sc20<128
  hdAcc:dAcc<512
  hf:f<=2
  hz:zrun<=5
  hpz:pz<=4
  hpd:pd<=6
  hs5:s5z<=1
  hst:started<=1
  hcl:curLen<=5
  hclLt:curHist<2^(curLen*64)
  hcurV:HistValid curHist U
  hhistV:HistValid hist U
  hst0:started=0 →
    f=0/\s5z=0/\pz=0/\pd=0/\zrun=2+curLen ∧
    y=stepZPowW zrun yInitBw ∧
    (∀ w∈zeroChainWords yInitBw zrun,w∈U) ∧
    List.Pairwise (fun a b=>¬ a ~r b) (zeroChainWords yInitBw zrun)
  hst1:started=1 →
    (zrun=0->f=1\/f=2) ∧
    (1<=zrun->f=0) ∧
    curLen=zrun
  hs5_1:started=1->s5z=1 →
    1<=pd ∧
    SeedMatch pz pd zrun y U ∧
    (0<curLen->∃ y0,PermW 8 y0/\curY0=enc8 y0/\y=stepZPowW curLen y0 ∧
      (∀ w∈zeroChainWords y0 curLen,w∈U) ∧
      List.Pairwise (fun a b=>¬ a ~r b) (zeroChainWords y0 curLen))
theorem safeBwChild_elim {PF:ℕ->ℕ->ℕ->Prop} {PS:ℕ->ℕ->ℕ->ℕ->ℕ->Prop}
    {st hist sc20 dAcc z d:ℕ} {y:List ℕ}
    (hyP:PermW 8 y) (hz1:1<=z) (hz4:z<=4) (hd:d=2\/d=3)
    (hsc:Nat.add (Nat.land st 63) 16=sc20) (hdAcc:Nat.shiftRight st 11=dAcc)
    (h:SafeBwChild PF PS st (enc8 y) hist z d) :
    let nsc:=sc20+4*z+4 - 9*d
    let nd:=dAcc+d
    let nidx:=z*6+(d - 1)
    let ny:=enc8 (stepZ_D_W z d y)
    let nh:=pushHist (packMacroEnt (enc8 y) z (7 - d) (inv32 (enc8 y))) hist
    if (Nat.ble 18 nsc&&Nat.blt (Nat.sub nsc 3) (fastMax nidx))=true then
      PF (Nat.lor (Nat.shiftLeft nd 11) (Nat.lor (Nat.shiftLeft nidx 6) (Nat.sub nsc 16))) ny nh
    else
      PS (packSlowSt nsc nd 2 0 0 z d 1 1 0 0) ny 0 0 nh:=by
  unfold SafeBwChild at h;dsimp only at h;rw [hsc,hdAcc] at h
  have hs:=stepZ_D_W_enc8 hyP
  have hnsc:Nat.sub (Nat.add sc20 (Nat.mul 4 z)) (Nat.sub (Nat.mul 9 d) 4)=sc20+4*z+4 - 9*d:=by
    simp only [Nat.add_eq,Nat.sub_eq,Nat.mul_eq];omega
  have hnidx:Nat.add (Nat.mul 6 z) (Nat.sub d 1)=z*6+(d - 1):=by
    simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq];omega
  rw [hnsc,hnidx] at h
  have hzd:(z=1/\d=2)\/(z=1/\d=3)\/(z=2/\d=2)\/(z=2/\d=3) ∨
      (z=3/\d=2)\/(z=3/\d=3)\/(z=4/\d=2)\/(z=4/\d=3):=by omega
  rcases hzd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · dsimp only at h ⊢;rw [←hs.1] at h;simpa [pushHist,packMacroEnt,← Nat.or_assoc] using h
  · dsimp only at h ⊢;rw [←hs.2.1] at h;simpa [pushHist,packMacroEnt,← Nat.or_assoc] using h
  · dsimp only at h ⊢;rw [←hs.2.2.1] at h;simpa [pushHist,packMacroEnt,← Nat.or_assoc] using h
  · dsimp only at h ⊢;rw [←hs.2.2.2.1] at h;simpa [pushHist,packMacroEnt,← Nat.or_assoc] using h
  · dsimp only at h ⊢;rw [←hs.2.2.2.2.1] at h;simpa [pushHist,packMacroEnt,← Nat.or_assoc] using h
  · dsimp only at h ⊢;rw [←hs.2.2.2.2.2.1] at h;simpa [pushHist,packMacroEnt,← Nat.or_assoc] using h
  · dsimp only at h ⊢;rw [←hs.2.2.2.2.2.2.1] at h;simpa [pushHist,packMacroEnt,← Nat.or_assoc] using h
  · dsimp only at h ⊢;rw [←hs.2.2.2.2.2.2.2] at h;simpa [pushHist,packMacroEnt,← Nat.or_assoc] using h
theorem bwWalk_fast_step {fuel:ℕ}
    (ihF:∀ {st yEnc hist sc20 dAcc pz pd} {y:List ℕ} {U:List (List ℕ)} {Ps:List (List (List ℕ))},
      st=Nat.lor (Nat.shiftLeft dAcc 11) (Nat.lor (Nat.shiftLeft (pz*6+(pd - 1)) 6) (sc20 - 16)) →
      yEnc=enc8 y->PermW 8 y->(∀ u∈U,PermW 8 u) →
      pz<=4->1<=pd->pd<=6->18<=sc20 →
      20*fuel+sc20+9*dAcc<=4586 →
      HistValid hist U →
      SeedMatch pz pd 0 y U →
      sc20 - 3<fastMax (pz*6+(pd - 1)) →
      BwChain y U sc20 dAcc 2 0 1 Ps →
      SafeBwFast fuel st yEnc hist->False)
    (ihS:∀ {sst yEnc curY0 curHist hist sc20 dAcc f zrun pz pd s5z started curLen}
      {y:List ℕ} {U:List (List ℕ)} {Ps:List (List (List ℕ))},
      BwSlowInv sst yEnc curY0 curHist hist sc20 dAcc f zrun pz pd s5z started curLen y U →
      20*fuel+sc20+9*dAcc<=4586 →
      BwChain y U sc20 dAcc f zrun started Ps →
      SafeBwSlow fuel sst yEnc curY0 curHist hist->False)
    {st yEnc hist sc20 dAcc pz pd} {y:List ℕ} {U:List (List ℕ)} {Ps:List (List (List ℕ))}
    (hst:st=Nat.lor (Nat.shiftLeft dAcc 11) (Nat.lor (Nat.shiftLeft (pz*6+(pd - 1)) 6) (sc20 - 16)))
    (hyEnc:yEnc=enc8 y) (hyP:PermW 8 y) (hUP:∀ u∈U,PermW 8 u)
    (hpz:pz<=4) (hpd1:1<=pd) (hpd6:pd<=6) (h18:18<=sc20)
    (hbud:20*(fuel+1)+sc20+9*dAcc<=4586)
    (hhistV:HistValid hist U)
    (hseed:SeedMatch pz pd 0 y U)
    (hfm:sc20 - 3<fastMax (pz*6+(pd - 1)))
    (hbw:BwChain y U sc20 dAcc 2 0 1 Ps)
    (hsafe:SafeBwFast (fuel+1) st yEnc hist):False:=by
  subst hst;subst hyEnc
  have hidx_lt:pz*6+(pd - 1)<30:=by omega
  have hfm27:=fastMax_le_27 hidx_lt
  have hsc16_lt:sc20 - 16<64:=by omega
  have ⟨u_sc16,u_idx,_,_⟩:=packFastSt_unpack (e19:=dAcc) hidx_lt hsc16_lt
  have u_dAcc:Nat.shiftRight (Nat.lor (Nat.shiftLeft dAcc 11) (Nat.lor (Nat.shiftLeft (pz*6+(pd - 1)) 6) (sc20 - 16))) 11=dAcc:=by
    rw [lor_shiftLeft_add0 (k:=6) hsc16_lt,lor_shiftLeft_add0 (k:=11) (by omega),shiftRight_eq_div0,
        Nat.mul_comm dAcc (2^11),Nat.mul_add_div (by omega),
        Nat.div_eq_of_lt (show (pz*6+(pd - 1))*2^6+(sc20 - 16)<2^11 by omega),Nat.add_zero]
  rcases bwFastMode_decompose hpz hpd1 hpd6 h18 hfm hyP hUP hseed hbw with
    ⟨z,d,rest,hz1,hz4,hd,hnew,hpw,hbit,rfl,hnext⟩
  have hcost_macro:=(bwChain_drop_macro hyP hz1 hz4 hd hbw).2.1
  have hzd:(z=1/\d=2)\/(z=1/\d=3)\/(z=2/\d=2)\/(z=2/\d=3) ∨
      (z=3/\d=2)\/(z=3/\d=3)\/(z=4/\d=2)\/(z=4/\d=3):=by omega
  have hsc20_eq:Nat.add (Nat.land (Nat.lor (Nat.shiftLeft dAcc 11) (Nat.lor (Nat.shiftLeft (pz*6+(pd - 1)) 6) (sc20 - 16))) 63) 16=sc20:=by
    rw [u_sc16];simp only [Nat.add_eq];omega
  have hnsc18:18<=sc20+4*z+4 - 9*d:=by rcases hd with rfl | rfl<;>(simp at hcost_macro;omega)
  have hbud':20*fuel+(sc20+4*z+4 - 9*d)+9*(dAcc+d)<=4586:=by
    rcases hd with rfl | rfl<;>(simp at hcost_macro;omega)
  let m8:=Nat.land (Nat.shiftRight fsBwLut8 (Nat.shiftLeft (Nat.land
    (Nat.lor (Nat.shiftLeft dAcc 11) (Nat.lor (Nat.shiftLeft (pz*6+(pd - 1)) 6) (sc20 - 16))) 2047) 3)) 255
  have hm8_bit:Nat.land m8 (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))≠0:=by
    dsimp only [m8];rw [u_idx];exact hbit
  have huseMask:∀ m,SafeBwMask (SafeBwPair fuel).1 (SafeBwPair fuel).2 m
      (Nat.lor (Nat.shiftLeft dAcc 11) (Nat.lor (Nat.shiftLeft (pz*6+(pd - 1)) 6) (sc20 - 16))) (enc8 y) hist →
      Nat.land m (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))≠0->False:=by
    intro m hmask hmb
    have hch0:SafeBwChild (SafeBwPair fuel).1 (SafeBwPair fuel).2
        (Nat.lor (Nat.shiftLeft dAcc 11) (Nat.lor (Nat.shiftLeft (pz*6+(pd - 1)) 6) (sc20 - 16))) (enc8 y) hist z d:=by
      rcases hzd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact hmask.1 hmb
      · exact hmask.2.1 hmb
      · exact hmask.2.2.1 hmb
      · exact hmask.2.2.2.1 hmb
      · exact hmask.2.2.2.2.1 hmb
      · exact hmask.2.2.2.2.2.1 hmb
      · exact hmask.2.2.2.2.2.2.1 hmb
      · exact hmask.2.2.2.2.2.2.2 hmb
    have hch:=safeBwChild_elim hyP hz1 hz4 hd hsc20_eq u_dAcc hch0
    dsimp only at hch
    have hU':∀ u∈U++macroWords y z d,PermW 8 u:=by
      clear hch hmask
      intro u hu;rcases List.mem_append.mp hu with h | h
      · exact hUP u h
      · rcases List.mem_append.mp h with h1 | h2
        · rcases List.mem_flatten.mp h1 with ⟨L,hL,huL⟩
          rcases List.mem_map.mp hL with ⟨j,_,rfl⟩
          rcases List.mem_map.mp huL with ⟨s,hs,rfl⟩
          exact permW_pieceBlkW (permW_seam5W (permW_stepZPowW hyP j)) (List.mem_range.mp hs)
        · rcases List.mem_map.mp h2 with ⟨s,hs,rfl⟩
          exact permW_pieceBlkW (permW_seam5W (permW_stepZPowW hyP z)) (by have:=List.mem_range.mp hs;omega)
    have hseed':SeedMatch z d 0 (stepZ_D_W z d y) (U++macroWords y z d):=
      seedMatch_of_macro hz1 hz4 (by omega) (by omega) hyP (fun _ hw=>List.mem_append_right _ hw) hpw
    have hnh_V:HistValid (pushHist (packMacroEnt (enc8 y) z (7 - d) (inv32 (enc8 y))) hist) (U++macroWords y z d):=by
      clear hch hmask
      refine histValid_pushHist (packMacroEnt_lt hyP (by omega) (by omega)) ?_
        (histValid_mono hhistV (fun _ hu=>List.mem_append_left _ hu))
      refine packMacroEnt_valid hyP (by omega) (by omega) (fun h hb hh hhb=>?_)
      by_cases hlt:h<z
      · simp only [hlt,↓reduceIte] at hhb
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatten.mpr
          ⟨_,List.mem_map.mpr ⟨h,List.mem_range.mpr hlt,rfl⟩,List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩⟩))
      · have heq:h=z:=by omega
        subst heq;simp only [Nat.lt_irrefl,↓reduceIte] at hhb
        exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩))
    by_cases hgoF:(Nat.ble 18 (sc20+4*z+4 - 9*d) &&
        Nat.blt (Nat.sub (sc20+4*z+4 - 9*d) 3) (fastMax (z*6+(d - 1))))=true
    · simp only [hgoF,↓reduceIte] at hch
      simp only [Bool.and_eq_true] at hgoF
      exact ihF rfl rfl (permW_stepZ_D_W hyP z (by omega)) hU' hz4 (by omega) (by omega)
        hnsc18 hbud' hnh_V hseed' (Nat.le_of_ble_eq_true hgoF.2) hnext hch
    · simp only [hgoF] at hch
      exact ihS ⟨rfl,rfl,permW_stepZ_D_W hyP z (by omega),hU',hnsc18,bwChain_sc20_lt hnext,
        by omega,by omega,by omega,hz4,by omega,by omega,by omega,by omega,
        by decide,histValid_zero _,hnh_V,fun h=>by omega,
        fun _=>⟨fun _=>Or.inr rfl,fun h=>by omega,rfl⟩,
        fun _ _=>⟨by omega,hseed',fun h=>by omega⟩⟩ hbud' hnext hch
  rcases hsafe with hm0 | hmask | ⟨md,km,hcoll,hmask⟩
  · exact hm8_bit (by dsimp only [m8];rw [hm0];exact Nat.zero_and _)
  · exact huseMask m8 hmask hm8_bit
  · by_cases hsurv:Nat.land (Nat.land m8 km) (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))≠0
    · exact huseMask (Nat.land m8 km) hmask hsurv
    · have hkill:Nat.land km (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))=0:=by
        by_contra hne
        have hne':Nat.land km (Nat.shiftLeft 1 (if d=2 then z - 1 else z+3))≠0:=hne
        apply hsurv
        rw [bit_test_ne_zero] at hm8_bit hne' ⊢
        change (m8 &&& km).testBit _=true
        rw [Nat.testBit_and,hm8_bit,hne'];rfl
      exact entCollFast_contra hyP (hhistV md (entCollFast_anc_ne_zero hcoll)) hUP hcoll hz1 hz4 hd hkill
        (fun z' hz' s hs u hu=>hnew _ (by
          by_cases hlt:z'<z
          · simp only [hlt,↓reduceIte] at hs
            exact List.mem_append_left _ (List.mem_flatten.mpr
              ⟨_,List.mem_map.mpr ⟨z',List.mem_range.mpr hlt,rfl⟩,List.mem_map.mpr ⟨s,List.mem_range.mpr hs,rfl⟩⟩)
          · have heq:z'=z:=by omega
            subst heq;simp only [Nat.lt_irrefl,↓reduceIte] at hs
            exact List.mem_append_right _ (List.mem_map.mpr ⟨s,List.mem_range.mpr hs,rfl⟩)) u hu)
theorem bwWalk_slow_step {fuel:ℕ}
    (ihF:∀ {st yEnc hist sc20 dAcc pz pd} {y:List ℕ} {U:List (List ℕ)} {Ps:List (List (List ℕ))},
      st=Nat.lor (Nat.shiftLeft dAcc 11) (Nat.lor (Nat.shiftLeft (pz*6+(pd - 1)) 6) (sc20 - 16)) →
      yEnc=enc8 y->PermW 8 y->(∀ u∈U,PermW 8 u) →
      pz<=4->1<=pd->pd<=6->18<=sc20 →
      20*fuel+sc20+9*dAcc<=4586 →
      HistValid hist U →
      SeedMatch pz pd 0 y U →
      sc20 - 3<fastMax (pz*6+(pd - 1)) →
      BwChain y U sc20 dAcc 2 0 1 Ps →
      SafeBwFast fuel st yEnc hist->False)
    (ihS:∀ {sst yEnc curY0 curHist hist sc20 dAcc f zrun pz pd s5z started curLen}
      {y:List ℕ} {U:List (List ℕ)} {Ps:List (List (List ℕ))},
      BwSlowInv sst yEnc curY0 curHist hist sc20 dAcc f zrun pz pd s5z started curLen y U →
      20*fuel+sc20+9*dAcc<=4586 →
      BwChain y U sc20 dAcc f zrun started Ps →
      SafeBwSlow fuel sst yEnc curY0 curHist hist->False)
    {sst yEnc curY0 curHist hist sc20 dAcc f zrun pz pd s5z started curLen}
    {y:List ℕ} {U:List (List ℕ)} {Ps:List (List (List ℕ))}
    (hinv:BwSlowInv sst yEnc curY0 curHist hist sc20 dAcc f zrun pz pd s5z started curLen y U)
    (hbud:20*(fuel+1)+sc20+9*dAcc<=4586)
    (hbw:BwChain y U sc20 dAcc f zrun started Ps)
    (hsafe:SafeBwSlow (fuel+1) sst yEnc curY0 curHist hist):False:=by
  have ⟨u_sc,u_d,u_f,_,u_z,u_pz,u_pd,u_s5,u_st,u_cl,_,_⟩:=
    packSlowSt_unpack (f:=f) (p01:=0) (zrun:=zrun) (pz:=pz) (pd:=pd)
      (s5z:=s5z) (started:=started) (curLen:=curLen) (e19:=0)
      hinv.hsc128 hinv.hdAcc (by have:=hinv.hf;omega) (by decide)
      (by have:=hinv.hz;omega) (by have:=hinv.hpz;omega) (by have:=hinv.hpd;omega)
      (by have:=hinv.hs5;omega) (by have:=hinv.hst;omega) (by have:=hinv.hcl;omega)
  rw [←hinv.hsst] at u_sc u_d u_f u_z u_pz u_pd u_s5 u_st u_cl
  rcases hsafe with ⟨hviol_ok,hbody⟩
  rw [u_sc,u_d,u_f] at hviol_ok
  rw [u_sc,u_f,u_z,u_pz,u_pd,u_s5,u_st] at hbody
  cases hbw with
  | done _ hv =>
    rcases hviol_ok rfl with ⟨h76,h105,h111⟩
    rcases hv with h77 | ⟨hd105,h75⟩ | ⟨hd111,h74⟩
    · omega
    · have:=h105 hd105;omega
    · have:=h111 hd111;omega
  | @step0 _ _ _ _ _ _ _ ek P rest _ hek hP hnew hpw hs5 hf1 hz5 hnext =>
    have hrm:Nat.land (bwRuleMask sc20 f zrun started) (Nat.shiftLeft 1 0)≠0:=
      bwRuleMask_bit_set hinv.hst (by omega) (fun _=>⟨hf1,hz5⟩) (fun h=>by omega)
    have hm42_bit:Nat.land (Nat.land (Nat.shiftRight (slowBwM42 sc20 f zrun pz pd s5z started) (Nat.mul 7 ek)) 127)
        (Nat.shiftLeft 1 0)≠0:=
      slowBwM42_bit_set hinv.hst hinv.hs5 hinv.hpz hinv.hpd hek (by omega) (fun _ hz1=>hs5 hz1) hrm
        hinv.hyP hinv.hUP (by have:=hinv.hsc18;omega) (fun hst1 hs51 _ _ =>
          ⟨⟨(hinv.hst1 hst1).1,(hinv.hst1 hst1).2.1⟩,(hinv.hs5_1 hst1 hs51).2.1,
            bwChain_to_locChain (by have:=hinv.hsc18;omega)
              (hst1▸BwChain.step0 hinv.hsc128 hek hP hnew hpw hs5 hf1 hz5 hnext),hP⟩)
    have hss:SafeBwSlowStep (SafeBwPair fuel).1 (SafeBwPair fuel).2 sst yEnc curY0 curHist hist ek (seam8 yEnc ek) 0:=by
      rcases hbody ek hek with hw0 | hno | ⟨md,sCol,hcol,hsurv⟩
      · rw [hw0] at hm42_bit;exact False.elim (hm42_bit (Nat.zero_and _))
      · exact hno 0 (by omega) hm42_bit
      · rw [u_cl] at hcol
        have hpe:seam8 yEnc ek=enc8 (seam8W y ek):=by rw [hinv.hyEnc,seam8_enc8 hinv.hyP ek]
        rw [hpe] at hcol
        have hpW:=permW_seam8W hinv.hyP ek
        have hsCol_lt:sCol<7:=by
          rcases hcol.2 with hc0 | ⟨_,_,_,_,_,hs,_⟩
          · rcases getSlowSlot_valid hinv.hcurV hinv.hhistV (entCollSlow_anc_ne_zero hcol) with ⟨u0,hu0,hinv0,_⟩
            rw [←hinv0,unseam5_enc8 hpW] at hc0
            exact False.elim (compose21_ne_zero hu0 (permW_unseam5W hpW) hc0)
          · exact hs
        exact False.elim (entCollSlow_contra hpW
          (getSlowSlot_valid hinv.hcurV hinv.hhistV (entCollSlow_anc_ne_zero hcol)) hinv.hUP hcol
          (d:=0) (by omega) hsCol_lt
          (fun s hs u hu=>hnew _ (hP▸List.mem_map.mpr ⟨s,List.mem_range.mpr hs,rfl⟩) u hu))
    clear hbody hviol_ok hm42_bit hrm
    unfold SafeBwSlowStep at hss
    rw [u_sc,u_d,u_z,u_pz,u_pd,u_s5,u_st,u_cl] at hss
    simp only [↓reduceIte] at hss
    have hpW:=permW_seam8W hinv.hyP ek
    have hpe:seam8 yEnc ek=enc8 (seam8W y ek):=by rw [hinv.hyEnc,seam8_enc8 hinv.hyP ek]
    have hyExit:excBlk6 (seam8 yEnc ek)=enc8 ((pieceBlkW (seam8W y ek) 6).rotate 7):=by
      rw [hpe];exact (excBlk_of_deficit hpW (d:=0) (by omega)).symm
    have hU':∀ u∈U++P,PermW 8 u:=by
      intro u hu;rcases List.mem_append.mp hu with h | h
      · exact hinv.hUP u h
      · rw [hP] at h;rcases List.mem_map.mp h with ⟨s,hs,rfl⟩
        exact permW_pieceBlkW hpW (List.mem_range.mp hs)
    have hse_lt:packSlowEnt (seam8 yEnc ek) 7 (inv32 (unseam5 (seam8 yEnc ek)))<2^64:=by
      rw [hpe];exact packSlowEnt_lt hpW (by omega)
    have hse_V:EntValid (packSlowEnt (seam8 yEnc ek) 7 (inv32 (unseam5 (seam8 yEnc ek)))) (U++P):=by
      rw [hpe]
      exact packSlowEnt_valid hpW (by omega) (fun hb hhb =>
        List.mem_append_right _ (hP▸List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩))
    have hcurLt':pushHist (packSlowEnt (seam8 yEnc ek) 7 (inv32 (unseam5 (seam8 yEnc ek)))) curHist<2^((curLen+1)*64):=by
      unfold pushHist;rw [lor_shiftLeft_add0 hse_lt]
      have hpow:2^((curLen+1)*64)=2^(curLen*64)*2^64:=by rw [←Nat.pow_add];congr 1;omega
      rw [hpow]
      calc curHist*2^64+packSlowEnt (seam8 yEnc ek) 7 (inv32 (unseam5 (seam8 yEnc ek)))
          < curHist*2^64+2^64:=Nat.add_lt_add_left hse_lt _
        _=(curHist+1)*2^64:=by rw [Nat.add_mul,Nat.one_mul]
        _<=2^(curLen*64)*2^64:=Nat.mul_le_mul_right _ hinv.hclLt
    have hcurV':HistValid (pushHist (packSlowEnt (seam8 yEnc ek) 7 (inv32 (unseam5 (seam8 yEnc ek)))) curHist) (U++P):=
      histValid_pushHist hse_lt hse_V (histValid_mono hinv.hcurV (fun _ hu=>List.mem_append_left _ hu))
    have hcl_le4:curLen<=4:=by
      by_cases hst0:started=0
      · have:=(hinv.hst0 hst0).2.2.2.2.1;omega
      · have:=(hinv.hst1 (by have:=hinv.hst;omega)).2.2;omega
    set ns5z:=bif (Nat.beq s5z 1&&Nat.beq ek 5) then 1 else 0
    have hns5z_le:ns5z<=1:=by dsimp only [ns5z];cases (Nat.beq s5z 1&&Nat.beq ek 5)<;>decide
    refine ihS ⟨rfl,hyExit,(permW_pieceBlkW hpW (by omega)).rotate 7,hU',
      by have:=hinv.hsc18;omega,bwChain_sc20_lt hnext,hinv.hdAcc,by omega,by omega,
      hinv.hpz,hinv.hpd,hns5z_le,hinv.hst,by omega,hcurLt',hcurV',
      histValid_mono hinv.hhistV (fun _ hu=>List.mem_append_left _ hu),?_,?_,?_⟩
      (by omega) hnext hss
    · intro hst0
      rcases hinv.hst0 hst0 with ⟨_,hs50,hpz0,hpd0,hz_eq,hy_eq,hzc_sub,hzc_pw⟩
      have hek5:ek=5:=hs5 (by omega)
      subst hek5
      have hns50:ns5z=0:=by dsimp only [ns5z];rw [hs50];rfl
      have hP5:P=pieceWords (seam5W (stepZPowW zrun yInitBw)) 7:=by rw [hP,hy_eq];rfl
      have hzc_succ:zeroChainWords yInitBw (zrun+1)=zeroChainWords yInitBw zrun++P:=by
        unfold zeroChainWords;rw [List.range_succ,List.map_append,List.map_singleton,List.flatten_append,List.flatten_singleton,hP5]
      have hstep1:(pieceBlkW (seam8W y 5) 6).rotate 7=stepZPowW (zrun+1) yInitBw:=by
        rw [hy_eq]
        have:∀ n (w:List ℕ),stepZ1W (stepZPowW n w)=stepZPowW (n+1) w:=fun n=>by
          induction n with | zero=>intro w;rfl | succ n' ihn=>intro w;exact ihn (stepZ1W w)
        exact this zrun yInitBw
      refine ⟨rfl,hns50,hpz0,hpd0,by omega,hstep1,?_,?_⟩
      · rw [hzc_succ];intro w hw
        rcases List.mem_append.mp hw with h | h;exact List.mem_append_left _ (hzc_sub w h);exact List.mem_append_right _ h
      · rw [hzc_succ,List.pairwise_append]
        exact ⟨hzc_pw,hpw,fun a ha b hb=>hnew b hb a (hzc_sub a ha)⟩
    · intro hst1
      exact ⟨fun h=>by omega,fun _=>rfl,by have:=(hinv.hst1 hst1).2.2;omega⟩
    · intro hst1 hns1
      have hs5_ek:s5z=1/\ek=5:=by
        dsimp only [ns5z] at hns1
        cases hb:(Nat.beq s5z 1&&Nat.beq ek 5) with
        | false=>rw [hb] at hns1;cases hns1
        | true=>simp only [Bool.and_eq_true] at hb;exact ⟨Nat.eq_of_beq_eq_true hb.1,Nat.eq_of_beq_eq_true hb.2⟩
      rcases hs5_ek with ⟨hs51,hek5⟩;subst hek5
      rcases hinv.hs5_1 hst1 hs51 with ⟨hpd1,hseed,hy0_ex⟩
      have hP5:P=pieceWords (seam5W y) 7:=hP
      refine ⟨hpd1,?_,?_⟩
      · change SeedMatch pz pd (zrun+1) (stepZ1W y) (U++P)
        rw [hP5];exact seedMatch_stepZ hinv.hyP hinv.hUP hseed (hP5▸hnew) (hP5▸hpw)
      · intro _
        by_cases hcl0:curLen=0
        · subst hcl0
          have hzc1:zeroChainWords y (0+1)=P:=by
            rw [hP5];simp [zeroChainWords,stepZPowW]
          exact ⟨y,hinv.hyP,by rw [hinv.hyEnc];rfl,rfl,
            fun w hw=>List.mem_append_right _ (hzc1▸hw),hzc1▸hpw⟩
        · rcases hy0_ex (by omega) with ⟨y0,hy0,hcy0,hy_eq,hzc_sub,hzc_pw⟩
          have hzc_succ:zeroChainWords y0 (curLen+1)=zeroChainWords y0 curLen++P:=by
            unfold zeroChainWords;rw [List.range_succ,List.map_append,List.map_singleton,List.flatten_append,List.flatten_singleton,hP5,hy_eq]
          have hstep1:(pieceBlkW (seam8W y 5) 6).rotate 7=stepZPowW (curLen+1) y0:=by
            rw [hy_eq]
            have:∀ n (w:List ℕ),stepZ1W (stepZPowW n w)=stepZPowW (n+1) w:=fun n=>by
              induction n with | zero=>intro w;rfl | succ n' ihn=>intro w;exact ihn (stepZ1W w)
            exact this curLen y0
          refine ⟨y0,hy0,by rw [beq_false_ne hcl0];exact hcy0,hstep1,?_,?_⟩
          · rw [hzc_succ];intro w hw
            rcases List.mem_append.mp hw with h | h;exact List.mem_append_left _ (hzc_sub w h);exact List.mem_append_right _ h
          · rw [hzc_succ,List.pairwise_append]
            exact ⟨hzc_pw,hpw,fun a ha b hb=>hnew b hb a (hzc_sub a ha)⟩
  | @stepPos _ _ _ _ _ _ _ ek d P rest _ hek hd1 hd6 hP hnew hpw hf0 hbd hnext =>
    have hrm:Nat.land (bwRuleMask sc20 f zrun started) (Nat.shiftLeft 1 d)≠0:=
      bwRuleMask_bit_set hinv.hst hd6 (fun h=>by omega) (fun _=>⟨hf0,hbd⟩)
    have hm42_bit:Nat.land (Nat.land (Nat.shiftRight (slowBwM42 sc20 f zrun pz pd s5z started) (Nat.mul 7 ek)) 127)
        (Nat.shiftLeft 1 d)≠0:=
      slowBwM42_bit_set hinv.hst hinv.hs5 hinv.hpz hinv.hpd hek hd6 (fun h=>by omega) hrm
        hinv.hyP hinv.hUP (by have:=hinv.hsc18;omega) (fun hst1 hs51 _ _ =>
          ⟨⟨(hinv.hst1 hst1).1,(hinv.hst1 hst1).2.1⟩,(hinv.hs5_1 hst1 hs51).2.1,
            bwChain_to_locChain (by have:=hinv.hsc18;omega)
              (hst1▸BwChain.stepPos hinv.hsc128 hek hd1 hd6 hP hnew hpw hf0 hbd hnext),hP⟩)
    have hss:SafeBwSlowStep (SafeBwPair fuel).1 (SafeBwPair fuel).2 sst yEnc curY0 curHist hist ek (seam8 yEnc ek) d:=by
      rcases hbody ek hek with hw0 | hno | ⟨md,sCol,hcol,hsurv⟩
      · rw [hw0] at hm42_bit;exact False.elim (hm42_bit (Nat.zero_and _))
      · exact hno d hd6 hm42_bit
      · rw [u_cl] at hcol
        have hpe:seam8 yEnc ek=enc8 (seam8W y ek):=by rw [hinv.hyEnc,seam8_enc8 hinv.hyP ek]
        rw [hpe] at hcol
        have hpW:=permW_seam8W hinv.hyP ek
        have hsCol_lt:sCol<7:=by
          rcases hcol.2 with hc0 | ⟨_,_,_,_,_,hs,_⟩
          · rcases getSlowSlot_valid hinv.hcurV hinv.hhistV (entCollSlow_anc_ne_zero hcol) with ⟨u0,hu0,hinv0,_⟩
            rw [←hinv0,unseam5_enc8 hpW] at hc0
            exact False.elim (compose21_ne_zero hu0 (permW_unseam5W hpW) hc0)
          · exact hs
        by_cases hlt:sCol<7 - d
        · exact False.elim (entCollSlow_contra hpW
            (getSlowSlot_valid hinv.hcurV hinv.hhistV (entCollSlow_anc_ne_zero hcol)) hinv.hUP hcol
            hd6 hlt (fun s hs u hu=>hnew _ (hP▸List.mem_map.mpr ⟨s,List.mem_range.mpr (by omega),rfl⟩) u hu))
        · refine hsurv d hd6 ?_
          rw [bit_test_ne_zero] at hm42_bit ⊢
          have hland:∀ a b:ℕ,(Nat.land a b).testBit d=(a.testBit d&&b.testBit d):=
            fun a b=>Nat.testBit_and a b d
          rw [hland,hm42_bit,sCol_mask_bit_set hsCol_lt hd6 (by omega)];rfl
    clear hbody hviol_ok hm42_bit hrm
    have hpW:=permW_seam8W hinv.hyP ek
    have hpe:seam8 yEnc ek=enc8 (seam8W y ek):=by rw [hinv.hyEnc,seam8_enc8 hinv.hyP ek]
    have hyExit:excBlkPos d (seam8 yEnc ek)=enc8 ((pieceBlkW (seam8W y ek) (6 - d)).rotate 7):=by
      rw [hpe];exact excBlk_pos_eq hpW hd1 hd6
    have hU':∀ u∈U++P,PermW 8 u:=by
      intro u hu;rcases List.mem_append.mp hu with h | h
      · exact hinv.hUP u h
      · rw [hP] at h;rcases List.mem_map.mp h with ⟨s,hs,rfl⟩
        exact permW_pieceBlkW hpW (by have:=List.mem_range.mp hs;omega)
    let isMac:=(Nat.beq curLen 0&&Nat.beq ek 5)||(Nat.blt 0 curLen&&Nat.beq s5z 1&&Nat.beq ek 5)
    let nh:=bif isMac then
        let my0:=bif Nat.beq curLen 0 then yEnc else curY0
        pushHist (packMacroEnt my0 curLen (Nat.add (Nat.sub 6 d) 1) (inv32 my0)) hist
      else
        pushHist (packSlowEnt (seam8 yEnc ek) (Nat.add (Nat.sub 6 d) 1) (inv32 (unseam5 (seam8 yEnc ek))))
          (appendHist curLen curHist hist)
    have hlim_eq:Nat.add (Nat.sub 6 d) 1=7 - d:=by simp only [Nat.add_eq,Nat.sub_eq];omega
    have hnh_V:HistValid nh (U++P):=by
      clear hss
      dsimp only [nh]
      cases hm:isMac with
      | false =>
        dsimp only [Bool.cond_false];rw [hpe,hlim_eq]
        have hse_lt:=packSlowEnt_lt hpW (lim:=7 - d) (by omega)
        have hse_V:EntValid (packSlowEnt (enc8 (seam8W y ek)) (7 - d) (inv32 (unseam5 (enc8 (seam8W y ek))))) (U++P):=
          packSlowEnt_valid hpW (by omega) (fun hb hhb =>
            List.mem_append_right _ (hP▸List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩))
        exact histValid_pushHist hse_lt hse_V (histValid_mono (histValid_appendHist hinv.hclLt hinv.hcurV hinv.hhistV)
          (fun _ hu=>List.mem_append_left _ hu))
      | true =>
        dsimp only [Bool.cond_true];rw [hlim_eq]
        dsimp only [isMac] at hm;simp only [Bool.or_eq_true,Bool.and_eq_true] at hm
        rcases hm with ⟨hcl0,hek5⟩ | ⟨⟨hclp,hs51⟩,hek5⟩
        · rw [hcl0];dsimp only [Bool.cond_true]
          have hcl0':=Nat.eq_of_beq_eq_true hcl0;have hek5':=Nat.eq_of_beq_eq_true hek5
          subst hcl0';subst hek5';rw [hinv.hyEnc]
          have hme_lt:=packMacroEnt_lt hinv.hyP (zLim:=0) (limLast:=7 - d) (by omega) (by omega)
          have hme_V:EntValid (packMacroEnt (enc8 y) 0 (7 - d) (inv32 (enc8 y))) (U++P):=
            packMacroEnt_valid hinv.hyP (by omega) (by omega) (fun h hb hh hhb=>by
              have hh0:h=0:=by omega
              subst hh0;simp only [Nat.lt_irrefl,↓reduceIte] at hhb
              exact List.mem_append_right _ (hP▸List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩))
          exact histValid_pushHist hme_lt hme_V (histValid_mono hinv.hhistV (fun _ hu=>List.mem_append_left _ hu))
        · have hclp':0<curLen:=Nat.le_of_ble_eq_true hclp
          have hs51':s5z=1:=Nat.eq_of_beq_eq_true hs51
          have hek5':ek=5:=Nat.eq_of_beq_eq_true hek5
          subst hs51';subst hek5'
          have hst1:started=1:=by
            by_contra hne;have:=(hinv.hst0 (by have:=hinv.hst;omega)).2.1;omega
          subst hst1
          rcases (hinv.hs5_1 rfl rfl).2.2 hclp' with ⟨y0,hy0,hcy0,hy_eq,hzc_sub,_⟩
          rw [beq_false_ne (by omega:curLen≠0)];dsimp only [Bool.cond_false];rw [hcy0]
          have hme_lt:=packMacroEnt_lt hy0 hinv.hcl (by omega:7 - d<=7)
          have hme_V:EntValid (packMacroEnt (enc8 y0) curLen (7 - d) (inv32 (enc8 y0))) (U++P):=
            packMacroEnt_valid hy0 hinv.hcl (by omega) (fun h hb hh hhb=>by
              by_cases hlt:h<curLen
              · simp only [hlt,↓reduceIte] at hhb
                exact List.mem_append_left _ (hzc_sub _ (List.mem_flatten.mpr
                  ⟨_,List.mem_map.mpr ⟨h,List.mem_range.mpr hlt,rfl⟩,List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩⟩))
              · have heq:h=curLen:=by omega
                subst heq;simp only [Nat.lt_irrefl,↓reduceIte] at hhb
                exact List.mem_append_right _ (hP▸hy_eq▸List.mem_map.mpr ⟨hb,List.mem_range.mpr hhb,rfl⟩))
          exact histValid_pushHist hme_lt hme_V (histValid_mono hinv.hhistV (fun _ hu=>List.mem_append_left _ hu))
    let nsc:=Nat.sub (Nat.add sc20 4) (Nat.mul 9 d)
    let nd:=Nat.add dAcc d
    let nf:=bif Nat.beq f 0 then (bif Nat.ble 2 d then 2 else 1) else (bif Nat.ble 2 d then 2 else f)
    let npz:=bif (Nat.beq f 0&&Nat.beq ek 5&&(Nat.beq s5z 1||Nat.beq started 0)) then zrun else 0
    let pz2:=bif Nat.ble npz 4 then npz else 4
    let nidx:=Nat.add (Nat.mul 6 pz2) (Nat.sub d 1)
    have hnsc18:18<=nsc:=by
      have hd_c:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
      rcases hd_c with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [nsc];simp only [Nat.add_eq,Nat.sub_eq,Nat.mul_eq];split_ifs at hbd<;>omega)
    have hbud':20*fuel+nsc+9*nd<=4586:=by
      have hd_c:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
      rcases hd_c with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [nsc,nd];simp only [Nat.add_eq,Nat.sub_eq,Nat.mul_eq];split_ifs at hbd<;>omega)
    have hnf_eq:nf=(if f=0 then (if 2<=d then 2 else 1) else (if 2<=d then 2 else f)):=by
      dsimp only [nf]
      by_cases hf0e:f=0
      · rw [hf0e,Nat.beq_refl];simp only [↓reduceIte,Bool.cond_true]
        by_cases h2:2<=d
        · rw [Nat.ble_eq.mpr h2];simp [h2]
        · rw [ble_eq_false_of_lt (by omega)];simp [h2]
      · rw [beq_false_ne hf0e];simp only [hf0e,↓reduceIte,Bool.cond_false]
        by_cases h2:2<=d
        · rw [Nat.ble_eq.mpr h2];simp [h2]
        · rw [ble_eq_false_of_lt (by omega)];simp [h2]
    have hpz2_le:pz2<=4:=by
      dsimp only [pz2];cases h:Nat.ble npz 4
      · exact Nat.le_refl 4
      · exact Nat.le_of_ble_eq_true h
    have hseed':SeedMatch pz2 d 0 ((pieceBlkW (seam8W y ek) (6 - d)).rotate 7) (U++P):=by
      clear hss
      by_cases hcond:f=0/\ek=5/\(s5z=1\/started=0)
      · rcases hcond with ⟨rfl,rfl,hs_or⟩
        have hnpz_eq:npz=zrun:=by
          dsimp only [npz];rw [Nat.beq_refl,Nat.beq_refl]
          have hb:(Nat.beq s5z 1||Nat.beq started 0)=true:=by rcases hs_or with rfl | rfl<;>simp
          rw [hb];rfl
        have hP5:P=pieceWords (seam5W y) (7 - d):=hP
        have hmacro_from:∀ (y0:List ℕ),PermW 8 y0->1 ≤ zrun->y=stepZPowW zrun y0 →
            (∀ w∈zeroChainWords y0 zrun,w∈U) →
            List.Pairwise (fun a b=>¬ a ~r b) (zeroChainWords y0 zrun) →
            SeedMatch pz2 d 0 ((pieceBlkW (seam5W y) (6 - d)).rotate 7) (U++P):=by
          intro y0 hy0 hzpos hy_eq hzc_sub hzc_pw
          by_cases hz4:zrun<=4
          · have hpz2_eq:pz2=zrun:=by dsimp only [pz2];rw [hnpz_eq,Nat.ble_eq.mpr hz4];rfl
            rw [hpz2_eq,hy_eq]
            refine seedMatch_of_macro hzpos hz4 hd1 hd6 hy0 ?_ ?_
            · intro w hw;rcases List.mem_append.mp hw with h | h
              · exact List.mem_append_left _ (hzc_sub w h)
              · exact List.mem_append_right _ (hP5▸hy_eq▸h)
            · unfold macroWords;rw [List.pairwise_append]
              exact ⟨hzc_pw,by rw [←hy_eq,← hP5];exact hpw,
                fun a ha b hb=>hnew b (by rw [hP5,hy_eq];exact hb) a (hzc_sub a ha)⟩
          · have hz5:zrun=5:=by have:=hinv.hz;omega
            have hpz2_4:pz2=4:=by dsimp only [pz2];rw [hnpz_eq,hz5];rfl
            rw [hpz2_4,hy_eq,hz5]
            have hstep4:stepZPowW 5 y0=stepZPowW 4 (stepZ1W y0):=rfl
            rw [hstep4]
            refine seedMatch_of_macro (by omega) (by omega) hd1 hd6 (permW_stepZ1W hy0) ?_ ?_
            · intro w hw;rcases List.mem_append.mp hw with h | h
              · exact List.mem_append_left _ (hzc_sub w (by rw [hz5];exact zeroChainWords_tail4 hy0 w h))
              · exact List.mem_append_right _ (by rw [hP5,hy_eq,hz5];exact h)
            · unfold macroWords;rw [List.pairwise_append]
              exact ⟨zeroChainWords_tail4_pw (by rw [←hz5];exact hzc_pw),
                by rw [←hstep4,← hz5,← hy_eq,← hP5];exact hpw,
                fun a ha b hb=>hnew b (by rw [hP5,hy_eq,hz5];exact hb) a
                  (hzc_sub a (by rw [hz5];exact zeroChainWords_tail4 hy0 a ha))⟩
        by_cases hst0:started=0
        · rcases hinv.hst0 hst0 with ⟨_,_,_,_,hz_eq,hy_eq,hzc_sub,hzc_pw⟩
          exact hmacro_from yInitBw yInitBw_props.1 (by omega) hy_eq hzc_sub hzc_pw
        · have hst1:started=1:=by have:=hinv.hst;omega
          have hs51:s5z=1:=by rcases hs_or with h | h;exact h;omega
          subst hst1;subst hs51
          have hcl_eq:curLen=zrun:=(hinv.hst1 rfl).2.2
          have hzpos:1<=zrun:=by
            by_contra h0;have hz0:zrun=0:=by omega
            rcases (hinv.hst1 rfl).1 hz0 with h1 | h2<;>omega
          rcases (hinv.hs5_1 rfl rfl).2.2 (by omega) with ⟨y0,hy0,_,hy_eq,hzc_sub,hzc_pw⟩
          exact hmacro_from y0 hy0 hzpos (hcl_eq▸hy_eq) (hcl_eq▸hzc_sub) (hcl_eq▸hzc_pw)
      · have hnpz0:npz=0:=by
          dsimp only [npz]
          have hb:(Nat.beq f 0&&Nat.beq ek 5&&(Nat.beq s5z 1||Nat.beq started 0))=false:=by
            cases h:(Nat.beq f 0&&Nat.beq ek 5&&(Nat.beq s5z 1||Nat.beq started 0)) with
            | false=>rfl
            | true =>
              simp only [Bool.and_eq_true,Bool.or_eq_true] at h
              exact False.elim (hcond ⟨Nat.eq_of_beq_eq_true h.1.1,Nat.eq_of_beq_eq_true h.1.2,
                h.2.imp Nat.eq_of_beq_eq_true Nat.eq_of_beq_eq_true⟩)
          rw [hb];rfl
        have hpz2_0:pz2=0:=by dsimp only [pz2];rw [hnpz0];rfl
        rw [hpz2_0]
        exact seedMatch_zero hd1 hd6 hpW (fun w hw=>List.mem_append_right _ (hP▸hw)) (hP▸hpw)
    have hnext':BwChain ((pieceBlkW (seam8W y ek) (6 - d)).rotate 7) (U++P) nsc nd nf 0 1 rest:=by
      rw [hnf_eq];exact hnext
    unfold SafeBwSlowStep at hss
    rw [u_sc,u_d,u_f,u_z,u_s5,u_st,u_cl] at hss
    simp only [show d≠0 by omega,↓reduceIte] at hss
    change (if (Nat.beq nf 2&&Nat.ble 18 nsc&&Nat.blt (Nat.sub nsc 3) (fastMax nidx))=true then
        (SafeBwPair fuel).1 (Nat.lor (Nat.shiftLeft nd 11) (Nat.lor (Nat.shiftLeft nidx 6) (Nat.sub nsc 16))) (excBlkPos d (seam8 yEnc ek)) nh
      else
        (SafeBwPair fuel).2 (packSlowSt nsc nd nf 0 0 pz2 d 1 1 0 0) (excBlkPos d (seam8 yEnc ek)) 0 0 nh) at hss
    by_cases hgo_f:(Nat.beq nf 2&&Nat.ble 18 nsc&&Nat.blt (Nat.sub nsc 3) (fastMax nidx))=true
    · simp only [hgo_f,↓reduceIte] at hss
      simp only [Bool.and_eq_true] at hgo_f
      have hnf2:nf=2:=Nat.eq_of_beq_eq_true hgo_f.1.1
      have hnsc_fm:nsc - 3<fastMax nidx:=Nat.le_of_ble_eq_true hgo_f.2
      have hnidx_eq:nidx=pz2*6+(d - 1):=by dsimp only [nidx];simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq];omega
      rw [hnidx_eq] at hnsc_fm
      rw [hnf2] at hnext'
      have hst_eq:Nat.lor (Nat.shiftLeft nd 11) (Nat.lor (Nat.shiftLeft nidx 6) (Nat.sub nsc 16)) =
          Nat.lor (Nat.shiftLeft nd 11) (Nat.lor (Nat.shiftLeft (pz2*6+(d - 1)) 6) (nsc - 16)):=
        congrArg (fun x=>Nat.lor (Nat.shiftLeft nd 11) (Nat.lor (Nat.shiftLeft x 6) (nsc - 16))) hnidx_eq
      exact ihF hst_eq hyExit ((permW_pieceBlkW hpW (by omega)).rotate 7) hU' hpz2_le hd1 hd6
        hnsc18 hbud' hnh_V hseed' hnsc_fm hnext' hss
    · simp only [hgo_f] at hss
      have hnf_le:nf<=2:=by rw [hnf_eq];split_ifs<;>have:=hinv.hf<;>omega
      have hnf_12:nf=1\/nf=2:=by
        rw [hnf_eq]
        by_cases hf0e:f=0
        · simp only [hf0e,↓reduceIte];split_ifs<;>omega
        · have hst1:started=1:=by
            by_contra h0;exact hf0e (hinv.hst0 (by have:=hinv.hst;omega)).1
          have hz0:zrun=0:=by
            by_contra hne;exact hf0e ((hinv.hst1 hst1).2.1 (by omega))
          simp only [hf0e,↓reduceIte]
          rcases (hinv.hst1 hst1).1 hz0 with rfl | rfl<;>(split_ifs<;>omega)
      exact ihS ⟨rfl,hyExit,(permW_pieceBlkW hpW (by omega)).rotate 7,hU',hnsc18,
        bwChain_sc20_lt hnext',by omega,hnf_le,by omega,hpz2_le,hd6,by omega,by omega,by omega,
        by decide,histValid_zero _,hnh_V,fun h=>by omega,
        fun _=>⟨fun _=>hnf_12,fun h=>by omega,rfl⟩,
        fun _ _=>⟨hd1,hseed',fun h=>by omega⟩⟩ hbud' hnext' hss
theorem bwWalk_contra:∀ fuel,
    (∀ {st yEnc hist sc20 dAcc pz pd} {y:List ℕ} {U:List (List ℕ)} {Ps:List (List (List ℕ))},
      st=Nat.lor (Nat.shiftLeft dAcc 11) (Nat.lor (Nat.shiftLeft (pz*6+(pd - 1)) 6) (sc20 - 16)) →
      yEnc=enc8 y->PermW 8 y->(∀ u∈U,PermW 8 u) →
      pz<=4->1<=pd->pd<=6->18<=sc20 →
      20*fuel+sc20+9*dAcc<=4586 →
      HistValid hist U →
      SeedMatch pz pd 0 y U →
      sc20 - 3<fastMax (pz*6+(pd - 1)) →
      BwChain y U sc20 dAcc 2 0 1 Ps →
      SafeBwFast fuel st yEnc hist->False) ∧
    (∀ {sst yEnc curY0 curHist hist sc20 dAcc f zrun pz pd s5z started curLen}
      {y:List ℕ} {U:List (List ℕ)} {Ps:List (List (List ℕ))},
      BwSlowInv sst yEnc curY0 curHist hist sc20 dAcc f zrun pz pd s5z started curLen y U →
      20*fuel+sc20+9*dAcc<=4586 →
      BwChain y U sc20 dAcc f zrun started Ps →
      SafeBwSlow fuel sst yEnc curY0 curHist hist->False)
  | 0=>⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ h=>False.elim h,
          fun _ _ _ h=>False.elim h⟩
  | fuel+1 =>
    let ⟨ihF,ihS⟩:=bwWalk_contra fuel
    ⟨bwWalk_fast_step ihF ihS,bwWalk_slow_step ihF ihS⟩
theorem hits22_bw_contra {i:ℕ} {hr:HitRec} {U:List (List ℕ)} {Ps:List (List (List ℕ))}
    (hi:i<22) (hget:hits22[i]?=some hr)
    (hU:∀ w∈U,PermW 8 w)
    (hcur:HistValid hr.curHist U) (hhist:HistValid hr.hist U)
    (hzc_sub:∀ w∈zeroChainWords yInit02 2,w∈U)
    (hpw02:List.Pairwise (fun a b=>¬ a ~r b) (zeroChainWords yInitBw 2))
    (hbw:BwChain [8,7,6,5,4,3,2,1] (U.map revBlk) hr.sc20 hr.dAcc 0 2 0 Ps):False:=by
  have ⟨hrevY,hsc62,hsc64,hd110,_,hrevV⟩:=hits22_revHist_valid hi hget hU hcur hhist
  have hsafe:=hits22_bw_safe i hi
  unfold SafeBwIdx at hsafe;rw [hget] at hsafe
  have hU_rev:∀ u∈U.map revBlk,PermW 8 u:=fun u hu=>by
    rcases List.mem_map.mp hu with ⟨w,hw,rfl⟩;exact permW_revBlk (hU w hw)
  have hinv:BwSlowInv (packSlowSt hr.sc20 hr.dAcc 0 0 2 0 0 0 0 0 0) hr.revY 0 0 hr.revHist
      hr.sc20 hr.dAcc 0 2 0 0 0 0 0 [8,7,6,5,4,3,2,1] (U.map revBlk):=
    ⟨rfl,hrevY.trans revBlk_range8_rotate7.2.symm,yInitBw_props.2.1▸permW_stepZPowW yInitBw_props.1 2,
     hU_rev,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,by omega,
     by decide,histValid_zero _,hrevV,
     fun _=>⟨rfl,rfl,rfl,rfl,rfl,yInitBw_props.2.1.symm,
       fun w hw=>by
         rcases List.mem_map.mp (yInitBw_props.2.2.2 w hw) with ⟨u,hu,rfl⟩
         exact List.mem_map.mpr ⟨u,hzc_sub u hu,rfl⟩,
       hpw02⟩,
     fun h=>by omega,fun h=>by omega⟩
  exact (bwWalk_contra 176).2 hinv (by omega) hbw hsafe
def phi (D:List ℕ):ℤ:=4*(D.length:ℤ) - 9*(D.sum:ℤ)
theorem phi_nil:phi []=0:=rfl
theorem phi_cons (x:ℕ) (xs:List ℕ):phi (x::xs)=4 - 9*(x:ℤ)+phi xs:=by
  unfold phi;simp only [List.length_cons,List.sum_cons];push_cast;ring
theorem phi_append (a b:List ℕ):phi (a++b)=phi a+phi b:=by
  unfold phi;simp only [List.length_append,List.sum_append];push_cast;ring
theorem phi_zeros {Z:List ℕ} (h:∀ z∈Z,z=0):phi Z=4*(Z.length:ℤ):=by
  unfold phi;rw [ChainC.sum_eq_zero_of_zeros Z h];simp
theorem phi_pos_le {B:List ℕ} (h:∀ x∈B,0<x):phi B ≤ -5*(B.length:ℤ):=by
  have h1:=ChainC.length_le_sum_of_pos B h
  unfold phi;omega
theorem phi_pos_excess {B:List ℕ} (h:∀ x∈B,0<x) (he:∃ x∈B,2 ≤ x) :
    phi B<=-14:=by
  induction B with
  | nil=>rcases he with ⟨_,hm,_⟩;cases hm
  | cons a tl ih =>
    rw [phi_cons]
    have htl:=phi_pos_le (fun x hx=>h x (List.mem_cons_of_mem _ hx))
    rcases he with ⟨x,hx,hx2⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · omega
    · have:=ih (fun y hy=>h y (List.mem_cons_of_mem _ hy)) ⟨x,hxt,hx2⟩
      have ha:=h a List.mem_cons_self;omega
theorem phi_pos_last1 {B0:List ℕ} (h:∀ x∈B0++[1],0<x)
    (he:∃ x∈B0++[1],2 ≤ x):phi (B0++[1]) ≤ -19:=by
  rw [phi_append,phi_cons,phi_nil]
  have he0:∃ x∈B0,2 ≤ x:=by
    rcases he with ⟨x,hx,hx2⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact ⟨x,h1,hx2⟩
    · rw [List.mem_singleton.mp h2] at hx2;omega
  have:=phi_pos_excess (fun x hx=>h x (List.mem_append_left _ hx)) he0;omega
theorem phi_pos_head {d:ℕ} {tl:List ℕ} (h:∀ x∈tl,0<x) :
    phi (d::tl)<=4 - 9*(d:ℤ) - 5*(tl.length:ℤ):=by
  rw [phi_cons];have:=phi_pos_le h;omega
def flatSegs (Z0:List ℕ) (segs:List (List ℕ × List ℕ)):List ℕ:=
  Z0++(segs.map (fun p=>p.1++p.2)).flatten
theorem flatSegs_nil (Z0:List ℕ):flatSegs Z0 []=Z0:=by simp [flatSegs]
theorem flatSegs_cons (Z0 B Z:List ℕ) (tl:List (List ℕ × List ℕ)) :
    flatSegs Z0 ((B,Z)::tl)=Z0++B++flatSegs Z tl:=by
  simp [flatSegs,List.append_assoc]
theorem flatSegs_append (Z0:List ℕ) (s1 s2:List (List ℕ × List ℕ)) :
    flatSegs Z0 (s1++s2)=flatSegs Z0 s1++(s2.map (fun p=>p.1++p.2)).flatten:=by
  simp [flatSegs,List.append_assoc]
structure ValidSegs (Z0:List ℕ) (segs:List (List ℕ × List ℕ)):Prop where
  z0_1:1<=Z0.length
  z0_5:Z0.length<=5
  z0_z:∀ z∈Z0,z=0
  ne:segs≠[]
  seg:∀ B Z,(B,Z)∈segs →
    B≠[]/\(∀ x∈B,1 ≤ x/\x ≤ 6)/\(∃ x∈B,2 ≤ x) ∧
    1 ≤ Z.length/\Z.length ≤ 5/\(∀ z∈Z,z=0)
  uRule:ChainC.UnitRule (flatSegs Z0 segs)
theorem ValidSegs.segAt {Z0:List ℕ} {segs:List (List ℕ × List ℕ)}
    (hv:ValidSegs Z0 segs) {r:ℕ} (hr:r<segs.length) :
    (segs[r]'hr).1≠[]/\(∀ x∈(segs[r]'hr).1,1 ≤ x/\x ≤ 6)/\(∃ x∈(segs[r]'hr).1,2 ≤ x) ∧
    1 ≤ (segs[r]'hr).2.length/\(segs[r]'hr).2.length ≤ 5/\(∀ z∈(segs[r]'hr).2,z=0):=
  hv.seg _ _ (List.getElem_mem hr)
theorem segs_split_at {α:Type} (l:List α) {r:ℕ} (hr1:1<=r) (hr:r<=l.length) :
    l=l.take (r - 1)++[l[r - 1]'(by omega)]++l.drop r:=by
  obtain ⟨m,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:r≠0)
  simp only [Nat.succ_sub_one,List.append_assoc,List.singleton_append]
  rw [←List.drop_eq_getElem_cons (by omega),List.take_append_drop]
theorem unitRule_infix {A B C:List ℕ} (h:ChainC.UnitRule (A++B++C)) :
    ChainC.UnitRule B:=fun L1 L2 z hB =>
  h (A++L1) (L2++C) z (by rw [hB];simp [List.append_assoc])
theorem validSegs_take {Z0:List ℕ} {segs:List (List ℕ × List ℕ)}
    (hv:ValidSegs Z0 segs) {r:ℕ} (hr1:1<=r) (hr:r<=segs.length) :
    ValidSegs Z0 (segs.take r):=by
  refine ⟨hv.z0_1,hv.z0_5,hv.z0_z,by intro h;simp [List.take_eq_nil_iff] at h;rcases h with rfl | h0;omega;exact hv.ne h0,
    fun B Z hm=>hv.seg B Z (List.mem_of_mem_take hm),?_⟩
  have hU:=hv.uRule
  rw [←List.take_append_drop r segs,flatSegs_append] at hU
  exact unitRule_infix (A:=[]) (C:=((segs.drop r).map (fun p=>p.1++p.2)).flatten) (by simpa using hU)
theorem validSegs_drop {Z0:List ℕ} {segs:List (List ℕ × List ℕ)}
    (hv:ValidSegs Z0 segs) {r:ℕ} (hr1:1<=r) (hr:r<segs.length) :
    ValidSegs (segs[r - 1]'(by omega)).2 (segs.drop r):=by
  have hs:=hv.segAt (r:=r - 1) (by omega)
  refine ⟨hs.2.2.2.1,hs.2.2.2.2.1,hs.2.2.2.2.2,
    by intro h;have:=congrArg List.length h;simp at this;omega,
    fun B Z hm=>hv.seg B Z (List.mem_of_mem_drop hm),?_⟩
  have hsp:=segs_split_at segs hr1 (by omega)
  have hU:=hv.uRule
  rw [hsp,flatSegs_append,flatSegs_append] at hU
  simp only [List.map_singleton,List.flatten_singleton] at hU
  exact unitRule_infix (A:=flatSegs Z0 (segs.take (r - 1))++(segs[r - 1]'(by omega)).1) (C:=[])
    (by simpa [flatSegs,List.append_assoc] using hU)
theorem decompose_sandwiched :
    ∀ (n:ℕ) (R W R':List ℕ),W.length ≤ n →
      1 ≤ R.length->R.length ≤ 5->(∀ z∈R,z=0) →
      1 ≤ R'.length->R'.length ≤ 5->(∀ z∈R',z=0) →
      ChainC.IsWindow W->ChainC.UnitRule (R++W++R') →
      (∀ x∈R++W++R',x ≤ 6) →
      (∀ a Z b,R++W++R'=a++Z++b->(∀ z∈Z,z=0)->Z.length ≤ 5) →
      ∃ segs,flatSegs R segs=R++W++R'/\ValidSegs R segs
  | 0,_,W,_,hlen,_,_,_,_,_,_,hW,_,_,_=>by
    rcases hW.first_partial with ⟨x,t,rfl,_⟩;simp at hlen
  | n+1,R,W,R',hlen,hR1,hR5,hzR,hR'1,hR'5,hzR',hW,hU,h6,hZ5=>by
    obtain ⟨B,rest,hW_eq,hBpos,hrest⟩:=ChainC.split_front (fun x=>0<x) W
    have hBne:B≠[]:=by
      intro h0;subst h0;rcases hW.first_partial with ⟨x,t,hxt,hx⟩
      rcases hrest with rfl | ⟨y,t',hyt,hy⟩
      · simp at hW_eq;rw [hW_eq] at hxt;cases hxt
      · rw [List.nil_append,hyt] at hW_eq;rw [hW_eq] at hxt
        cases hxt;exact hy hx
    have hB6:∀ x∈B,1 ≤ x/\x ≤ 6:=fun x hx =>
      ⟨hBpos x hx,h6 x (by rw [hW_eq];exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hx)))⟩
    rcases hrest with rfl | ⟨z0,rest',rfl,hz0⟩
    · rw [List.append_nil] at hW_eq;subst W
      have hBex:=hW.excess [] B [] (by simp) hBne hBpos (Or.inl rfl) (Or.inl rfl)
      exact ⟨[(B,R')],by simp [flatSegs,List.append_assoc],
        ⟨hR1,hR5,hzR,List.cons_ne_nil _ _,fun B1 Z1 hm=>by
          rcases List.mem_singleton.mp hm with h;injection h with h1 h2;subst h1;subst h2
          exact ⟨hBne,hB6,hBex,hR'1,hR'5,hzR'⟩,by simpa [flatSegs,List.append_assoc] using hU⟩⟩
    · have hz0_eq:z0=0:=by omega
      subst hz0_eq
      obtain ⟨Z,W',hZ_eq,hZz,hW'⟩:=ChainC.split_front (fun x=>x=0) (0::rest')
      have hZne:Z≠[]:=by
        intro h0;subst h0;rw [List.nil_append] at hZ_eq
        rcases hW' with h | ⟨y,t,h,hy⟩
        · rw [h] at hZ_eq;cases hZ_eq
        · rw [h] at hZ_eq;cases hZ_eq;exact hy rfl
      have hBex:=hW.excess [] B (0::rest') (by simp [hW_eq]) hBne hBpos (Or.inl rfl) (Or.inr ⟨rest',rfl⟩)
      have hW'ne:W'≠[]:=by
        intro h0;subst h0;rw [List.append_nil] at hZ_eq
        rcases hW.last_partial with ⟨init,y,hy_eq,hy⟩
        obtain ⟨tZ,htZ⟩:=(ChainC.zeros_forms hZne hZz).2
        have:init++[y]=(B++tZ)++[0]:=by rw [←hy_eq,hW_eq,hZ_eq,htZ,List.append_assoc]
        have:=ChainC.last_eq_of_concat_eq this;omega
      have hW'first:∃ x t,W'=x::t/\0<x:=by
        rcases hW' with rfl | ⟨y,t,rfl,hy⟩
        · exact absurd rfl hW'ne
        · exact ⟨y,t,rfl,by omega⟩
      have hW'last:∃ init y,W'=init++[y]/\0<y:=by
        rcases ChainC.nil_or_concat W' with rfl | ⟨init,y,rfl⟩
        · exact absurd rfl hW'ne
        · rcases hW.last_partial with ⟨init0,y0,hy0_eq,hy0⟩
          have:init0++[y0]=(B++Z++init)++[y]:=by
            rw [←hy0_eq,hW_eq,hZ_eq];simp [List.append_assoc]
          rw [ChainC.last_eq_of_concat_eq this] at hy0
          exact ⟨init,y,rfl,hy0⟩
      have hZ5':Z.length<=5:=
        hZ5 (R++B) Z (W'++R') (by rw [hW_eq,hZ_eq];simp [List.append_assoc]) hZz
      have hU':ChainC.UnitRule (Z++W'++R'):=
        unitRule_infix (A:=R++B) (C:=[]) (by rw [hW_eq,hZ_eq] at hU;simpa [List.append_assoc] using hU)
      have hW'win:ChainC.IsWindow W':=by
        obtain ⟨tZ,htZ⟩:=(ChainC.zeros_forms hZne hZz).2
        obtain ⟨tR',htR'⟩:=(ChainC.zeros_forms (by intro h;simp [h] at hR'1) hzR').1
        exact ChainC.isWindow_of_context (X:=tZ) (Y:=tR')
          (by rw [htZ,htR'] at hU';simpa [List.append_assoc] using hU') hW'first hW'last
      have hW'len:W'.length<=n:=by
        have h1:=congrArg List.length hW_eq;have h2:=congrArg List.length hZ_eq
        simp at h1 h2;have:1<=B.length:=List.length_pos_of_ne_nil hBne;omega
      obtain ⟨segs',hflat',hv'⟩:=decompose_sandwiched n Z W' R' hW'len
        (List.length_pos_of_ne_nil hZne) hZ5' hZz hR'1 hR'5 hzR' hW'win hU'
        (fun x hx=>h6 x (by rw [hW_eq,hZ_eq];simp [List.append_assoc] at hx ⊢;tauto))
        (fun a Z2 b heq hz2=>hZ5 (R++B++a) Z2 b
          (by rw [hW_eq,hZ_eq];simp only [List.append_assoc] at heq ⊢;rw [←heq]) hz2)
      have hflat_all:flatSegs R ((B,Z)::segs')=R++W++R':=by
        rw [flatSegs_cons,hflat',hW_eq,hZ_eq];simp [List.append_assoc]
      refine ⟨(B,Z)::segs',hflat_all,
        ⟨hR1,hR5,hzR,List.cons_ne_nil _ _,fun B1 Z1 hm=>by
          rcases List.mem_cons.mp hm with h | h
          · injection h with h1 h2;subst h1;subst h2
            exact ⟨hBne,hB6,hBex,List.length_pos_of_ne_nil hZne,hZ5',hZz⟩
          · exact hv'.seg B1 Z1 h,
        by rw [hflat_all];exact hU⟩⟩
def segA (Z0:List ℕ) (segs:List (List ℕ × List ℕ)) (r:ℕ):ℤ:=
  phi (flatSegs Z0 (segs.take r))
def runZ (Z0:List ℕ) (segs:List (List ℕ × List ℕ)) (j:ℕ):List ℕ:=
  if j=0 then Z0 else (segs.getD (j - 1) ([],[])).2
theorem runZ_succ {Z0:List ℕ} {segs:List (List ℕ × List ℕ)} {j:ℕ} (hj:j<segs.length) :
    runZ Z0 segs (j+1)=(segs[j]'hj).2:=by
  unfold runZ;simp only [Nat.add_eq_zero_iff,one_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel]
  rw [getD_eq_getElem0 _ _ hj]
theorem runZ_pos {Z0:List ℕ} {segs:List (List ℕ × List ℕ)} {j:ℕ} (hj1:1<=j) (hjm:j<=segs.length) :
    runZ Z0 segs j=(segs[j - 1]'(by omega)).2:=by
  unfold runZ;simp only [show j≠0 by omega,↓reduceIte];rw [getD_eq_getElem0 _ _ (by omega)]
theorem segA_zero (Z0:List ℕ) (segs:List (List ℕ × List ℕ)) :
    segA Z0 segs 0=phi Z0:=by simp [segA,flatSegs]
theorem segA_succ {Z0:List ℕ} {segs:List (List ℕ × List ℕ)} {r:ℕ} (hr:r<segs.length) :
    segA Z0 segs (r+1)=segA Z0 segs r+phi (segs[r]'hr).1+phi (segs[r]'hr).2:=by
  unfold segA
  rw [List.take_succ_eq_append_getElem hr,flatSegs_append,phi_append]
  simp [phi_append,Int.add_assoc]
theorem segA_full (Z0:List ℕ) (segs:List (List ℕ × List ℕ)) :
    segA Z0 segs segs.length=phi (flatSegs Z0 segs):=by simp [segA]
theorem segA_suffix {Z0:List ℕ} {segs:List (List ℕ × List ℕ)} {r:ℕ}
    (hr1:1<=r) (hr:r<segs.length) :
    phi (flatSegs (segs[r - 1]'(by omega)).2 (segs.drop r)) =
      segA Z0 segs segs.length - segA Z0 segs r+phi (segs[r - 1]'(by omega)).2:=by
  have h1:flatSegs Z0 segs=flatSegs Z0 (segs.take r)++((segs.drop r).map (fun p=>p.1++p.2)).flatten:=by
    rw [←flatSegs_append,List.take_append_drop]
  have h2:=congrArg phi h1;rw [phi_append] at h2
  have h3:phi (flatSegs (segs[r - 1]'(by omega)).2 (segs.drop r)) =
      phi (segs[r - 1]'(by omega)).2+phi (((segs.drop r).map (fun p=>p.1++p.2)).flatten):=by
    unfold flatSegs;rw [phi_append]
  unfold segA at *;rw [List.take_length];omega
theorem list_map_split {α β:Type} {f:α->β} {L:List α} {a b:List β}
    (h:L.map f=a++b):∃ L1 L2,L=L1++L2/\L1.map f=a/\L2.map f=b:=by
  refine ⟨L.take a.length,L.drop a.length,(List.take_append_drop _ _).symm,?_,?_⟩
  · rw [List.map_take,h,List.take_left]
  · rw [List.map_drop,h,List.drop_left]
theorem fiveZero_seg_bound {L:List (List (List ℕ))} {Z0:List ℕ} {segs:List (List ℕ × List ℕ)}
    (hL:IsWChain 8 L) (hdef:wdef 8 L=flatSegs Z0 segs) (hv:ValidSegs Z0 segs)
    {r:ℕ} (hr:r+1<segs.length) (hz5:(segs[r]'(by omega)).2.length=5) :
    7<=(segs[r]'(by omega)).1.getLast (hv.segAt (r:=r) (by omega)).1 +
        (segs[r+1]'hr).1.head (hv.segAt hr).1:=by
  set s0:=segs[r]'(by omega);set s1:=segs[r+1]'hr
  have hs0:=hv.segAt (r:=r) (by omega)
  have hs1:=hv.segAt hr
  set d1:=s0.1.getLast hs0.1;set d2:=s1.1.head hs1.1
  have hd1:=hs0.2.1 d1 (List.getLast_mem hs0.1)
  have hd2:=hs1.2.1 d2 (List.head_mem hs1.1)
  by_cases h6:d1=6\/d2=6
  · omega
  · have hsp:segs=segs.take r++[s0,s1]++segs.drop (r+2):=by
      have h1:=(List.take_append_drop r segs).symm
      have h2:segs.drop r=s0::segs.drop (r+1):=List.drop_eq_getElem_cons (by omega)
      have h3:segs.drop (r+1)=s1::segs.drop (r+2):=List.drop_eq_getElem_cons hr
      rw [h2,h3] at h1;simpa [List.append_assoc] using h1
    obtain ⟨B0i,hB0i⟩:∃ B0i,s0.1=B0i++[d1]:=⟨s0.1.dropLast,(List.dropLast_append_getLast hs0.1).symm⟩
    obtain ⟨B1t,hB1t⟩:∃ B1t,s1.1=d2::B1t:=⟨s1.1.tail,(List.cons_head_tail hs1.1).symm⟩
    have hZeq:s0.2=[0,0,0,0,0]:=by
      match h:s0.2 with
      | [a,b,c,d,e] =>
        have ha:=hs0.2.2.2.2.2 a (by rw [h];simp);have hb:=hs0.2.2.2.2.2 b (by rw [h];simp)
        have hc:=hs0.2.2.2.2.2 c (by rw [h];simp);have hd:=hs0.2.2.2.2.2 d (by rw [h];simp)
        have he:=hs0.2.2.2.2.2 e (by rw [h];simp);subst ha;subst hb;subst hc;subst hd;subst he;rfl
      | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | _::_::_::_::_::_::_=>simp [h] at hz5
    have hflat:wdef 8 L=(flatSegs Z0 (segs.take r)++B0i)++([d1,0,0,0,0,0,d2] ++
        (B1t++s1.2++((segs.drop (r+2)).map (fun p=>p.1++p.2)).flatten)):=by
      rw [hdef];conv_lhs=>rw [hsp]
      rw [flatSegs_append,flatSegs_append]
      simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil]
      rw [hB0i,hZeq,hB1t];simp [List.append_assoc]
    obtain ⟨La,Lbc,hL1,_,hbc⟩:=list_map_split hflat
    obtain ⟨L7,Lc,hL2,h7,_⟩:=list_map_split hbc
    have h7len:L7.length=7:=by have:=congrArg List.length h7;simp at this;exact this
    match L7,h7len,h7,hL2 with
    | [P0,Z1,Z2,Z3,Z4,Z5,P6],_,h7,hL2 =>
      simp only [List.map_cons,List.map_nil,List.cons.injEq,and_true] at h7
      have hinf:IsWChain 8 [P0,Z1,Z2,Z3,Z4,Z5,P6]:=
        hL.infix ⟨La,Lc,by rw [hL1,hL2];simp [List.append_assoc]⟩
      have hsz:=fun P (hm:P∈[P0,Z1,Z2,Z3,Z4,Z5,P6])=>hinf.size_le P hm
      have hP0l:7 - P0.length=d1:=h7.1
      have hP6l:7 - P6.length=d2:=h7.2.2.2.2.2.2
      have hZ1l:Z1.length=7:=by have:=hsz Z1 (by simp);omega
      have hZ2l:Z2.length=7:=by have:=hsz Z2 (by simp);omega
      have hZ3l:Z3.length=7:=by have:=hsz Z3 (by simp);omega
      have hZ4l:Z4.length=7:=by have:=hsz Z4 (by simp);omega
      have hZ5l:Z5.length=7:=by have:=hsz Z5 (by simp);omega
      have h5c:=fiveZeroColl hinf (by omega) (by omega) hZ1l hZ2l hZ3l hZ4l hZ5l (by omega) (by omega)
      omega
    | [],h,_,_ | [_],h,_,_ | [_,_],h,_,_ | [_,_,_],h,_,_ | [_,_,_,_],h,_,_
    | [_,_,_,_,_],h,_,_ | [_,_,_,_,_,_],h,_,_
    | _::_::_::_::_::_::_::_::_,h,_,_=>simp at h
theorem exists_last_min {Z0:List ℕ} {segs:List (List ℕ × List ℕ)}
    (hv:ValidSegs Z0 segs) (hAm:48<=segA Z0 segs segs.length) :
    2<=segs.length ∧
    ∃ k<segs.length,2 ≤ (runZ Z0 segs k).length/\segA Z0 segs k ≤ 20 ∧
      ∀ r,k<r->r<segs.length->2 ≤ (runZ Z0 segs r).length->segA Z0 segs k+1 ≤ segA Z0 segs r:=by
  have hm2:2<=segs.length:=by
    by_contra hlt
    have hm1:segs.length=1:=by have:=List.length_pos_of_ne_nil hv.ne;omega
    have h0:=segA_succ (Z0:=Z0) (segs:=segs) (r:=0) (by omega)
    rw [hm1] at hAm;rw [segA_zero,phi_zeros hv.z0_z] at h0
    have hs:=hv.segAt (r:=0) (by omega)
    have hB:=phi_pos_excess (fun x hx=>(hs.2.1 x hx).1) hs.2.2.1
    rw [phi_zeros hs.2.2.2.2.2] at h0;have:=hv.z0_5;have:=hs.2.2.2.2.1;change segA Z0 segs 1=_ at h0;omega
  refine ⟨hm2,?_⟩
  have hex20:∃ j<segs.length,2 ≤ (runZ Z0 segs j).length/\segA Z0 segs j ≤ 20:=by
    by_cases h0:2<=Z0.length
    · exact ⟨0,by omega,by simpa [runZ] using h0,by rw [segA_zero,phi_zeros hv.z0_z];have:=hv.z0_5;omega⟩
    · have hall_or:(∀ j<segs.length,(runZ Z0 segs j).length=1) ∨
          ∃ j<segs.length,2 ≤ (runZ Z0 segs j).length:=by
        by_cases h:∃ j<segs.length,2 ≤ (runZ Z0 segs j).length
        · exact Or.inr h
        · left;intro j hj
          have h1:1<=(runZ Z0 segs j).length:=by
            by_cases hj0:j=0
            · subst hj0;simpa [runZ] using hv.z0_1
            · rw [runZ_pos (by omega) (by omega)];exact (hv.segAt (r:=j - 1) (by omega)).2.2.2.1
          have h2:¬ 2<=(runZ Z0 segs j).length:=fun hc=>h ⟨j,hj,hc⟩
          omega
      rcases hall_or with hall | hex
      · exfalso
        have hle4:∀ j<segs.length,segA Z0 segs j ≤ 4:=by
          intro j;induction j with
          | zero=>intro _;rw [segA_zero,phi_zeros hv.z0_z];have:=hall 0 (by omega);simp [runZ] at this;omega
          | succ j ih =>
            intro hj
            have hstep:=segA_succ (Z0:=Z0) (segs:=segs) (r:=j) (by omega)
            have hs:=hv.segAt (r:=j) (by omega)
            have hB:=phi_pos_excess (fun x hx=>(hs.2.1 x hx).1) hs.2.2.1
            have hZl:(segs[j]'(by omega)).2.length=1:=by
              have:=hall (j+1) hj;rwa [runZ_succ (by omega)] at this
            rw [phi_zeros hs.2.2.2.2.2] at hstep;have:=ih (by omega);omega
        have hlast:=segA_succ (Z0:=Z0) (segs:=segs) (r:=segs.length - 1) (by omega)
        have hEq:segs.length - 1+1=segs.length:=by omega
        rw [hEq] at hlast
        have hs:=hv.segAt (r:=segs.length - 1) (by omega)
        have hB:=phi_pos_excess (fun x hx=>(hs.2.1 x hx).1) hs.2.2.1
        rw [phi_zeros hs.2.2.2.2.2] at hlast;have:=hle4 (segs.length - 1) (by omega);omega
      · have hfirst:∀ n,(∃ j<n,j<segs.length/\2 ≤ (runZ Z0 segs j).length) →
            ∃ j0<segs.length,2 ≤ (runZ Z0 segs j0).length/\∀ i<j0,(runZ Z0 segs i).length<2:=by
          intro n;induction n with
          | zero=>rintro ⟨j,hj,_⟩;omega
          | succ n ih =>
            rintro ⟨j,hjn,hjm,hj2⟩
            by_cases hlt:∃ i<n,i<segs.length/\2 ≤ (runZ Z0 segs i).length
            · exact ih hlt
            · have heq:j=n:=by by_contra hne;exact hlt ⟨j,by omega,hjm,hj2⟩
              subst heq;exact ⟨j,hjm,hj2,fun i hi=>by by_contra hge;exact hlt ⟨i,hi,by omega,by omega⟩⟩
        obtain ⟨j0,hj0m,hj02,hprev⟩:=hfirst segs.length (let ⟨j,h1,h2⟩:=hex;⟨j,h1,h1,h2⟩)
        have hj0pos:0<j0:=by
          by_contra h;have hj0z:j0=0:=by omega
          subst hj0z;simp [runZ] at hj02;omega
        have hle4:∀ i<j0,segA Z0 segs i ≤ 4:=by
          intro i;induction i with
          | zero=>intro _;rw [segA_zero,phi_zeros hv.z0_z];omega
          | succ i ih =>
            intro hij
            have hstep:=segA_succ (Z0:=Z0) (segs:=segs) (r:=i) (by omega)
            have hs:=hv.segAt (r:=i) (by omega)
            have hB:=phi_pos_excess (fun x hx=>(hs.2.1 x hx).1) hs.2.2.1
            have hZl:(segs[i]'(by omega)).2.length<2:=by
              have:=hprev (i+1) hij;rwa [runZ_succ (by omega)] at this
            rw [phi_zeros hs.2.2.2.2.2] at hstep;have:=ih (by omega);omega
        have hstep:=segA_succ (Z0:=Z0) (segs:=segs) (r:=j0 - 1) (by omega)
        have hEq:j0 - 1+1=j0:=by omega
        rw [hEq] at hstep
        have hs:=hv.segAt (r:=j0 - 1) (by omega)
        have hB:=phi_pos_excess (fun x hx=>(hs.2.1 x hx).1) hs.2.2.1
        rw [phi_zeros hs.2.2.2.2.2] at hstep;have:=hle4 (j0 - 1) (by omega)
        exact ⟨j0,hj0m,hj02,by omega⟩
  have hmin:∀ n,(∃ j<n,j<segs.length/\2 ≤ (runZ Z0 segs j).length) →
      ∃ k<n,k<segs.length/\2 ≤ (runZ Z0 segs k).length ∧
        (∀ i<n,i<segs.length->2 ≤ (runZ Z0 segs i).length->segA Z0 segs k ≤ segA Z0 segs i) ∧
        (∀ r,k<r->r<n->r<segs.length->2 ≤ (runZ Z0 segs r).length->segA Z0 segs k+1 ≤ segA Z0 segs r):=by
    intro n;induction n with
    | zero=>rintro ⟨j,hj,_⟩;omega
    | succ n ih =>
      rintro ⟨j,hjn,hjm,hj2⟩
      by_cases hprev:∃ i<n,i<segs.length/\2 ≤ (runZ Z0 segs i).length
      · obtain ⟨k,hkn,hkm,hk2,hkle,hklast⟩:=ih hprev
        by_cases hn_ok:n<segs.length/\2<=(runZ Z0 segs n).length/\segA Z0 segs n<=segA Z0 segs k
        · exact ⟨n,by omega,hn_ok.1,hn_ok.2.1,
            fun i hin him hi2=>by
              by_cases hi:i=n;subst hi;exact le_refl _;exact le_trans hn_ok.2.2 (hkle i (by omega) him hi2),
            fun r hr1 hr2 _ _=>by omega⟩
        · exact ⟨k,by omega,hkm,hk2,
            fun i hin him hi2=>by
              by_cases hi:i=n
              · subst hi;by_contra hgt;exact hn_ok ⟨him,hi2,by omega⟩
              · exact hkle i (by omega) him hi2,
            fun r hr1 hr2 hrm hr2'=>by
              by_cases hrn:r=n
              · subst hrn;by_contra hle;exact hn_ok ⟨hrm,hr2',by omega⟩
              · exact hklast r hr1 (by omega) hrm hr2'⟩
      · have heq:j=n:=by by_contra hne;exact hprev ⟨j,by omega,hjm,hj2⟩
        subst heq;exact ⟨j,by omega,hjm,hj2,
          fun i hin him hi2=>by
            by_cases hi:i=j;subst hi;exact le_refl _;exact absurd ⟨i,by omega,him,hi2⟩ hprev,
          fun r hr1 hr2 _ _=>by omega⟩
  obtain ⟨j0,hj0m,hj02,hj0le⟩:=hex20
  obtain ⟨k,_,hkm,hk2,hkle,hklast⟩:=hmin segs.length ⟨j0,hj0m,hj0m,hj02⟩
  exact ⟨k,hkm,hk2,le_trans (hkle j0 hj0m hj0m hj02) hj0le,fun r hr1 hr2 hr2'=>hklast r hr1 hr2 hr2 hr2'⟩
theorem downward_AC_bounds {L:List (List (List ℕ))} {Z0:List ℕ} {segs:List (List ℕ × List ℕ)}
    (hL:IsWChain 8 L) (hdef:wdef 8 L=flatSegs Z0 segs) (hv:ValidSegs Z0 segs)
    {k:ℕ} (hk:k<segs.length) (hAm:48<=segA Z0 segs segs.length) (hAk20:segA Z0 segs k<=20)
    (hlast:∀ r,k<r->r<segs.length->2 ≤ (runZ Z0 segs r).length->segA Z0 segs k+1 ≤ segA Z0 segs r) :
    (∀ r,k<r->r ≤ segs.length->segA Z0 segs k - 1 ≤ segA Z0 segs r) ∧
    (∀ r,k ≤ r->(hrm:r<segs.length) →
      segA Z0 segs k - 19<=segA Z0 segs r+phi (segs[r]'hrm).1 ∧
      ((segs[r]'hrm).1.getLast (hv.segAt hrm).1<=4 →
        segA Z0 segs k - 15<=segA Z0 segs r+phi (segs[r]'hrm).1)):=by
  have hA:∀ d r,segs.length - r=d->k<r->r ≤ segs.length->segA Z0 segs k - 1 ≤ segA Z0 segs r:=by
    intro d;induction d using Nat.strongRecOn with
    | ind d ih =>
      intro r hd hkr hrm
      by_cases htop:r=segs.length
      · subst htop;omega
      · have hrun_r:runZ Z0 segs r=(segs[r - 1]'(by omega)).2:=runZ_pos (by omega) (by omega)
        by_cases hzr2:2<=(segs[r - 1]'(by omega)).2.length
        · have:=hlast r hkr (by omega) (by rw [hrun_r];exact hzr2);omega
        · have hstep:=segA_succ (Z0:=Z0) (segs:=segs) (r:=r) (by omega)
          have hs:=hv.segAt (r:=r) (by omega)
          have hB:=phi_pos_excess (fun x hx=>(hs.2.1 x hx).1) hs.2.2.1
          rw [phi_zeros hs.2.2.2.2.2] at hstep
          have hnext:segA Z0 segs k - 1<=segA Z0 segs (r+1):=
            ih (segs.length - (r+1)) (by omega) (r+1) rfl (by omega) (by omega)
          by_cases htop1:r+1=segs.length
          · rw [htop1] at hstep;omega
          · have hrun1:runZ Z0 segs (r+1)=(segs[r]'(by omega)).2:=runZ_succ (by omega)
            by_cases hz4:(segs[r]'(by omega)).2.length<=4
            · by_cases hz1:(segs[r]'(by omega)).2.length=1
              · omega
              · have:=hlast (r+1) (by omega) (by omega) (by rw [hrun1];omega);omega
            · have hz5:(segs[r]'(by omega)).2.length=5:=by omega
              have hA1:=hlast (r+1) (by omega) (by omega) (by rw [hrun1];omega)
              set d1:=(segs[r]'(by omega)).1.getLast hs.1
              have h5c:=fiveZero_seg_bound hL hdef hv (r:=r) (by omega) hz5
              obtain ⟨B0,hB0⟩:∃ B0,(segs[r]'(by omega)).1=B0++[d1]:=
                ⟨_,(List.dropLast_append_getLast hs.1).symm⟩
              by_cases hd1_ge3:3<=d1
              · have hB3:phi (segs[r]'(by omega)).1<=-23:=by
                  rw [hB0,phi_append,phi_cons,phi_nil]
                  have:=phi_pos_le (fun x hx=>(hs.2.1 x (hB0▸List.mem_append_left _ hx)).1);omega
                omega
              · by_cases hBlen:2<=(segs[r]'(by omega)).1.length
                · have hB19:phi (segs[r]'(by omega)).1<=-19:=by
                    by_cases hd1_1:d1=1
                    · rw [hd1_1] at hB0;exact hB0▸phi_pos_last1 (hB0▸fun x hx=>(hs.2.1 x hx).1) (hB0▸hs.2.2.1)
                    · rw [hB0,phi_append,phi_cons,phi_nil]
                      have hB0ne:1<=B0.length:=by have:=congrArg List.length hB0;simp at this;omega
                      have:=phi_pos_le (fun x hx=>(hs.2.1 x (hB0▸List.mem_append_left _ hx)).1)
                      have:=hs.2.1 d1 (List.getLast_mem hs.1);omega
                  omega
                · have hB0nil:B0=[]:=List.eq_nil_of_length_eq_zero (by have:=congrArg List.length hB0;simp at this;omega)
                  have hd1_2:d1=2:=by
                    rcases hs.2.2.1 with ⟨x,hx,hx2⟩
                    rw [hB0,hB0nil,List.nil_append,List.mem_singleton] at hx;omega
                  have hstep2:=segA_succ (Z0:=Z0) (segs:=segs) (r:=r+1) (by omega)
                  change segA Z0 segs (r+2)=_ at hstep2
                  have hs2:=hv.segAt (r:=r+1) (by omega)
                  obtain ⟨t2,ht2⟩:∃ t2,(segs[r+1]'(by omega)).1=(segs[r+1]'(by omega)).1.head hs2.1::t2:=
                    ⟨_,(List.cons_head_tail hs2.1).symm⟩
                  have hB2:phi (segs[r+1]'(by omega)).1<=-41:=by
                    have:=phi_pos_head (d:=(segs[r+1]'(by omega)).1.head hs2.1) (tl:=t2)
                      (fun x hx=>(hs2.2.1 x (ht2▸List.mem_cons_of_mem _ hx)).1)
                    rw [←ht2] at this;omega
                  rw [phi_zeros hs2.2.2.2.2.2] at hstep2
                  have hA2:segA Z0 segs k - 1<=segA Z0 segs (r+2):=
                    ih (segs.length - (r+2)) (by omega) (r+2) rfl (by omega) (by omega)
                  have hB1:phi (segs[r]'(by omega)).1=-14:=by
                    rw [hB0,hB0nil,hd1_2];rfl
                  omega
  have hA':∀ r,k<r->r ≤ segs.length->segA Z0 segs k - 1 ≤ segA Z0 segs r:=fun r h1 h2 =>
    hA (segs.length - r) r rfl h1 h2
  refine ⟨hA',fun r hkr hrm=>?_⟩
  have hstep:=segA_succ (Z0:=Z0) (segs:=segs) (r:=r) hrm
  have hs:=hv.segAt hrm
  rw [phi_zeros hs.2.2.2.2.2] at hstep
  have hA1:segA Z0 segs k - 1<=segA Z0 segs (r+1):=hA' (r+1) (by omega) (by omega)
  by_cases htop:r+1=segs.length
  · rw [htop] at hstep;exact ⟨by omega,fun _=>by omega⟩
  · have hrun1:runZ Z0 segs (r+1)=(segs[r]'hrm).2:=runZ_succ hrm
    by_cases hz4:(segs[r]'hrm).2.length<=4
    · by_cases hz1:(segs[r]'hrm).2.length=1
      · exact ⟨by omega,fun _=>by omega⟩
      · have:=hlast (r+1) (by omega) (by omega) (by rw [hrun1];omega)
        exact ⟨by omega,fun _=>by omega⟩
    · have hz5:(segs[r]'hrm).2.length=5:=by omega
      have hA1':=hlast (r+1) (by omega) (by omega) (by rw [hrun1];omega)
      refine ⟨by omega,fun hd1_4=>?_⟩
      have h5c:=fiveZero_seg_bound hL hdef hv (r:=r) (by omega) hz5
      have hs2:=hv.segAt (r:=r+1) (by omega)
      obtain ⟨t2,ht2⟩:∃ t2,(segs[r+1]'(by omega)).1=(segs[r+1]'(by omega)).1.head hs2.1::t2:=
        ⟨_,(List.cons_head_tail hs2.1).symm⟩
      have hB2_23:phi (segs[r+1]'(by omega)).1<=4 - 9*((segs[r+1]'(by omega)).1.head hs2.1:ℤ) - 5*(t2.length:ℤ):=by
        have:=phi_pos_head (d:=(segs[r+1]'(by omega)).1.head hs2.1) (tl:=t2)
          (fun x hx=>(hs2.2.1 x (ht2▸List.mem_cons_of_mem _ hx)).1)
        rwa [←ht2] at this
      have hstep2:=segA_succ (Z0:=Z0) (segs:=segs) (r:=r+1) (by omega)
      change segA Z0 segs (r+2)=_ at hstep2
      rw [phi_zeros hs2.2.2.2.2.2] at hstep2
      by_cases htop2:r+2=segs.length
      · rw [htop2] at hstep2;omega
      · have hrun2:runZ Z0 segs (r+2)=(segs[r+1]'(by omega)).2:=runZ_succ (by omega)
        by_cases hz2_4:(segs[r+1]'(by omega)).2.length<=4
        · by_cases hz2_1:(segs[r+1]'(by omega)).2.length=1
          · have:=hA' (r+2) (by omega) (by omega);omega
          · have:=hlast (r+2) (by omega) (by omega) (by rw [hrun2];omega);omega
        · have hz2_5:(segs[r+1]'(by omega)).2.length=5:=by omega
          have hA2:=hlast (r+2) (by omega) (by omega) (by rw [hrun2];omega)
          by_cases ht2ne:1<=t2.length
          · omega
          · by_cases hd2_4:4<=(segs[r+1]'(by omega)).1.head hs2.1
            · omega
            · have ht2nil:t2=[]:=by cases t2 with | nil=>rfl | cons _ _=>simp at ht2ne
              have hd2_3:(segs[r+1]'(by omega)).1.head hs2.1=3:=by omega
              have hgl2:(segs[r+1]'(by omega)).1.getLast hs2.1=3:=by
                have h:=congrArg List.getLast? ht2
                rw [ht2nil,List.getLast?_eq_some_getLast hs2.1,List.getLast?_singleton,hd2_3] at h
                exact Option.some.inj h
              have h5c2:=fiveZero_seg_bound hL hdef hv (r:=r+1) (by omega) hz2_5
              rw [hgl2] at h5c2
              have hs3:=hv.segAt (r:=r+2) (by omega)
              have h5c2':7<=3+(segs[r+2]'(by omega)).1.head hs3.1:=h5c2
              obtain ⟨t3,ht3⟩:∃ t3,(segs[r+2]'(by omega)).1=(segs[r+2]'(by omega)).1.head hs3.1::t3:=
                ⟨_,(List.cons_head_tail hs3.1).symm⟩
              have hB3_32:phi (segs[r+2]'(by omega)).1<=-32:=by
                have:=phi_pos_head (d:=(segs[r+2]'(by omega)).1.head hs3.1) (tl:=t3)
                  (fun x hx=>(hs3.2.1 x (ht3▸List.mem_cons_of_mem _ hx)).1)
                rw [←ht3] at this;omega
              have hstep3:=segA_succ (Z0:=Z0) (segs:=segs) (r:=r+2) (by omega)
              change segA Z0 segs (r+3)=_ at hstep3
              rw [phi_zeros hs3.2.2.2.2.2] at hstep3
              have hA3:=hA' (r+3) (by omega) (by omega);omega
theorem piecesDefSum_eq (Ps:List (List (List ℕ))) :
    piecesDefSum Ps=(wdef 8 Ps).sum:=rfl
theorem piecesEndSc_of_fwdChain {y U sc20 f p01 zrun started Ps}
    (hst:started<=1)
    (h:FwdChain y U sc20 f p01 zrun started Ps) :
    (piecesEndSc sc20 Ps:ℤ)=(sc20:ℤ)+phi (wdef 8 Ps):=by
  induction h with
  | done=>simp [piecesEndSc,wdef,phi_nil]
  | @step0 y U sc20 f zrun ek P rest _ _ hP _ _ _ _ _ _ ih =>
    have hPl:P.length=7:=by rw [hP,pieceWords_length]
    change (piecesEndSc (sc20+4 - 9*(7 - P.length)) rest:ℤ)=_
    rw [hPl,Nat.sub_self,Nat.mul_zero,Nat.sub_zero,ih (by omega)]
    have hw:wdef 8 (P::rest)=0::wdef 8 rest:=by simp [wdef,hPl]
    rw [hw,phi_cons];push_cast;ring
  | @stepPos y U sc20 f p01 zrun started ek d P rest _ _ hd1 hd6 hP _ _ hst0 hst1 _ ih =>
    have hPl:P.length=7 - d:=by rw [hP,pieceWords_length]
    have h9d:9*d<=sc20+4:=by
      have hd_c:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
      by_cases hs0:started=0
      · have hb:=hst0 hs0;rcases hd_c with rfl | rfl | rfl | rfl | rfl | rfl<;>(simp at hb;omega)
      · have hb:=(hst1 (by omega)).2.2;rcases hd_c with rfl | rfl | rfl | rfl | rfl | rfl<;>(simp at hb;omega)
    change (piecesEndSc (sc20+4 - 9*(7 - P.length)) rest:ℤ)=_
    rw [hPl,show 7 - (7 - d)=d by omega,ih (by omega)]
    have hw:wdef 8 (P::rest)=d::wdef 8 rest:=by simp [wdef,hPl];omega
    rw [hw,phi_cons,Nat.cast_sub h9d];push_cast;ring
theorem zeroChainWords_yInitBw2_pw :
    List.Pairwise (fun a b=>¬ a ~r b) (zeroChainWords yInitBw 2):=by
  have hnd:((zeroChainWords yInitBw 2).map (fun w=>rot7 (enc8 w))).Nodup:=by decide
  have hp:∀ w∈zeroChainWords yInitBw 2,PermW 8 w:=fun w hw=>by
    rcases List.mem_flatten.mp hw with ⟨P,hP,hwP⟩
    rcases List.mem_map.mp hP with ⟨j,_,rfl⟩
    rcases List.mem_map.mp hwP with ⟨s,hs,rfl⟩
    exact permW_pieceBlkW (permW_seam5W (permW_stepZPowW yInitBw_props.1 j)) (List.mem_range.mp hs)
  rw [List.Nodup,List.pairwise_map] at hnd
  exact hnd.imp_of_mem (fun {a b} ha hb hne hrot=>hne ((rot7_enc8_eq_iff (hp a ha) (hp b hb)).mpr hrot))
theorem step_piece_geom {P_prev P:List (List ℕ)} {rest:List (List (List ℕ))} {U:List (List ℕ)}
    (hC:IsWChain 8 (P_prev::P::rest))
    (hU:∀ w∈(P::rest).flatten,∀ u∈U,¬ u ~r w) :
    let d:=7 - P.length
    ∃ ek<6,
      P=pieceWords (seam8W ((P_prev.getLast (hC.pieces_ne P_prev (by simp))).rotate 7) ek) (7 - d) ∧
      (∀ w∈P,∀ u∈U,¬ u ~r w) ∧
      List.Pairwise (fun a b=>¬ a ~r b) P ∧
      (P.getLast (hC.pieces_ne P (by simp))).rotate 7 =
        (pieceBlkW (seam8W ((P_prev.getLast (hC.pieces_ne P_prev (by simp))).rotate 7) ek) (6 - d)).rotate 7 ∧
      (∀ w∈rest.flatten,∀ u∈U++P,¬ u ~r w) ∧
      (P_prev.length=7->P.length=7->ek=5):=by
  have hne0:=hC.pieces_ne P_prev (by simp)
  have hne1:=hC.pieces_ne P (by simp)
  have hsz1:=hC.size_le P (by simp)
  have hPpos:1<=P.length:=List.length_pos_of_ne_nil hne1
  have hprevLast:=hC.words P_prev (by simp) _ (List.getLast_mem hne0)
  have hPhdP:=hC.words P (by simp) _ (List.head_mem hne1)
  obtain ⟨ek,hek6,hPhd⟩:=seam8W_of_wlink hprevLast hPhdP ((List.isChain_cons_cons.mp hC.seams).1 hne0 hne1)
  have hcls:List.Pairwise (fun a b=>¬ a ~r b) (P_prev++(P++rest.flatten)):=by
    simpa [List.flatten_cons] using hC.classes
  have hcls1:=List.pairwise_append.mp (List.pairwise_append.mp hcls).2.1
  have hPeq:P=pieceWords (seam8W ((P_prev.getLast hne0).rotate 7) ek) (7 - (7 - P.length)):=by
    rw [show 7 - (7 - P.length)=P.length by omega,← hPhd]
    exact piece_eq_pieceWords P hne1 hsz1 (hC.words P (by simp)) (hC.doors P (by simp)) hcls1.1
  refine ⟨ek,hek6,hPeq,
    fun w hw u hu=>hU w (by simp [hw]) u hu,hcls1.1,?_,?_,?_⟩
  · have hgl:=pieceWords_getLast (seam8W ((P_prev.getLast hne0).rotate 7) ek) (7 - (7 - P.length)) (by omega)
    rw [show 7 - (7 - P.length) - 1=6 - (7 - P.length) by omega] at hgl
    have hgl':P.getLast hne1=pieceBlkW (seam8W ((P_prev.getLast hne0).rotate 7) ek) (6 - (7 - P.length)):=by
      simpa [←hPeq] using hgl
    rw [hgl']
  · intro w hw u hu
    rcases List.mem_append.mp hu with h | h
    · exact hU w (by simp [hw]) u h
    · exact hcls1.2.2 u h w hw
  · intro h0 h1
    have hs5:=two_zeros_seam5 (hC.infix ⟨[],rest,by simp⟩) h0 h1
    rw [hPhd] at hs5
    exact seam8W_inj (hprevLast.rotate 7) hek6 (by omega) hs5
theorem build_fwd_zeroBlock :
    ∀ (PsZ:List (List (List ℕ))) (P_prev:List (List ℕ)) (rest:List (List (List ℕ)))
      (y:List ℕ) (U:List (List ℕ)) (sc20 f zrun:ℕ)
      (hC:IsWChain 8 (P_prev::(PsZ++rest))),
      y=(P_prev.getLast (hC.pieces_ne P_prev (by simp))).rotate 7 →
      (∀ w∈(PsZ++rest).flatten,∀ u∈U,¬ u ~r w) →
      (∀ P∈PsZ,P.length=7) →
      (1<=zrun->P_prev.length=7) →
      f≠1->zrun+PsZ.length<=5->sc20+4*PsZ.length<128 →
      (∀ (Plast:List (List ℕ)) (hne:Plast≠[]),
        Plast=(P_prev::PsZ).getLast (List.cons_ne_nil _ _) →
        FwdChain ((Plast.getLast hne).rotate 7) (U++PsZ.flatten) (sc20+4*PsZ.length)
          (if PsZ=[] then f else 0) 0 (zrun+PsZ.length) 1 rest) →
      FwdChain y U sc20 f 0 zrun 1 (PsZ++rest)
  | [],P_prev,rest,y,U,sc20,f,zrun,hC,hy,_,_,_,_,_,_,hcont=>by
    subst hy;simpa using hcont P_prev (hC.pieces_ne P_prev (by simp)) rfl
  | P::PsZ',P_prev,rest,y,U,sc20,f,zrun,hC,hy,hU,h7,hprev7,hf1,hz5,h128,hcont=>by
    subst hy
    have hP7:P.length=7:=h7 P List.mem_cons_self
    obtain ⟨ek,hek6,hPeq,hnew,hpw,hgl,hU',hs5⟩:=step_piece_geom hC hU
    simp only [hP7,Nat.sub_self,Nat.sub_zero] at hPeq hgl
    refine FwdChain.step0 (by simp at h128;omega) hek6 hPeq hnew hpw
      (fun hz1=>hs5 (hprev7 hz1) hP7) hf1 (by simp at hz5;omega) ?_
    have hC':IsWChain 8 (P::(PsZ'++rest)):=hC.infix ⟨[P_prev],[],by simp⟩
    have hnext:=build_fwd_zeroBlock PsZ' P rest
      ((P.getLast (hC'.pieces_ne P (by simp))).rotate 7) (U++P) (sc20+4) 0 (zrun+1) hC' rfl
      hU' (fun Q hQ=>h7 Q (List.mem_cons_of_mem _ hQ)) (fun _=>hP7)
      (by omega) (by simp at hz5;omega) (by simp at h128;omega) (fun Plast hne hPl=>by
        have hPl':Plast=(P_prev::P::PsZ').getLast (List.cons_ne_nil _ _):=by
          rw [hPl,List.getLast_cons (List.cons_ne_nil _ _)]
        have hc:=hcont Plast hne hPl'
        simp only [List.length_cons,List.flatten_cons,
          show sc20+4*(PsZ'.length+1)=sc20+4+4*PsZ'.length by omega,
          show zrun+(PsZ'.length+1)=zrun+1+PsZ'.length by omega,
          show (P::PsZ'=[])<->False by simp,↓reduceIte] at hc
        simpa [show (if PsZ'=[] then 0 else 0)=0 by split_ifs<;>rfl] using hc)
    rwa [←hgl]
theorem build_fwd_posBlock :
    ∀ (PsB:List (List (List ℕ))) (P_prev:List (List ℕ)) (rest:List (List (List ℕ)))
      (y:List ℕ) (U:List (List ℕ)) (sc20 f p01 zrun started:ℕ) (Ak Cr:ℤ)
      (hC:IsWChain 8 (P_prev::(PsB++rest))) (hneB:PsB≠[]),
      y=(P_prev.getLast (hC.pieces_ne P_prev (by simp))).rotate 7 →
      (∀ w∈(PsB++rest).flatten,∀ u∈U,¬ u ~r w) →
      (∀ x∈wdef 8 PsB,1 ≤ x/\x ≤ 6) →
      (started=0\/f=0->∃ x∈wdef 8 PsB,2 ≤ x) →
      (started=0\/f=0->p01=0) →
      (started=0->sc20=28) →
      started<=1->f<=2 →
      (started=1->(p01=1->2<=(wdef 8 PsB).head (by simp [wdef,hneB])) ∧
        (p01=0->f=0->(if 2<=zrun then 29 else 27)<=sc20)) →
      (started=1->f=1->p01=1) →
      (started=1->f=2->p01=0) →
      (∀ a b z,wdef 8 PsB=a++1::z::b->a=[]->(started=0\/f=0)->2 ≤ z) →
      sc20<128 →
      (sc20:ℤ)+phi (wdef 8 PsB)=28+Cr - Ak →
      Ak - 19<=Cr →
      ((wdef 8 PsB).getLast (by simp [wdef,hneB])<=4->Ak - 15<=Cr) →
      (∀ (Plast:List (List ℕ)) (hne:Plast≠[]),
        Plast=PsB.getLast hneB →
        FwdChain ((Plast.getLast hne).rotate 7) (U++PsB.flatten) (Int.toNat (28+Cr - Ak))
          2 0 0 1 rest) →
      FwdChain y U sc20 f p01 zrun started (PsB++rest)
  | [],_,_,_,_,_,_,_,_,_,_,_,_,hne,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_=>absurd rfl hne
  | P::PsB',P_prev,rest,y,U,sc20,f,p01,zrun,started,Ak,Cr,hC,_,hy,hU,hB6,
      hBex,hp01_0,hst0_28,hst_le,hf_le,hst1_g,hf1p,hf2p,hu1,h128,hsum,hCr19,hCr15,hcont=>by
    subst hy
    set d:=7 - P.length
    have hd6':=hB6 d (by simp [wdef,d])
    have hd1:1<=d:=hd6'.1;have hd6:d<=6:=hd6'.2
    obtain ⟨ek,hek6,hPeq,hnew,hpw,hgl,hU',_⟩:=step_piece_geom hC hU
    have hphi_cons:phi (wdef 8 (P::PsB'))=4 - 9*(d:ℤ)+phi (wdef 8 PsB'):=by
      simp [wdef,phi_cons,d]
    have hphi_tl:phi (wdef 8 PsB')<=-5*(PsB'.length:ℤ):=by
      have:=phi_pos_le (fun x hx=>(hB6 x (List.mem_cons_of_mem _ hx)).1);simpa [wdef] using this
    have hthr:(if d=1 then 22 else if d=2 then 31 else if d=3 then 40 else if d=4 then 49 else if d=5 then 54 else 63)<=sc20+4:=by
      have hsc_next:(sc20:ℤ)+4 - 9*(d:ℤ)=28+Cr - Ak - phi (wdef 8 PsB'):=by omega
      cases PsB' with
      | nil =>
        have hgl_eq:(wdef 8 [P]).getLast (by simp [wdef])=d:=rfl
        have hphi0:phi (wdef 8 [])=0:=rfl
        have hd_c:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
        rcases hd_c with hd_e | hd_e | hd_e | hd_e | hd_e | hd_e
        · have:=hCr15 (by omega);simp [hd_e];omega
        · have:=hCr15 (by omega);simp [hd_e];omega
        · have:=hCr15 (by omega);simp [hd_e];omega
        · have:=hCr15 (by omega);simp [hd_e];omega
        · simp [hd_e];omega
        · simp [hd_e];omega
      | cons Q tl =>
        have h5:phi (wdef 8 (Q::tl))<=-5:=by simp at hphi_tl;omega
        have hd_c:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
        rcases hd_c with hd_e | hd_e | hd_e | hd_e | hd_e | hd_e<;>(simp [hd_e];omega)
    have hd1_36:(started=0\/f=0)->d=1->36<=sc20+4:=by
      intro hsf hd1eq
      cases PsB' with
      | nil=>rcases hBex hsf with ⟨x,hx,hx2⟩;simp [wdef] at hx;omega
      | cons Q tl =>
        set d2:=7 - Q.length
        have hd2_ge2:2<=d2:=hu1 [] (wdef 8 tl) d2 (by simp [wdef,d,d2,hd1eq]) rfl hsf
        have hphi_tl2:phi (wdef 8 tl)<=-5*(tl.length:ℤ):=by
          have:=phi_pos_le (fun x hx=>(hB6 x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))).1);simpa [wdef] using this
        have hphiQ:phi (wdef 8 (Q::tl))=4 - 9*(d2:ℤ)+phi (wdef 8 tl):=by simp [wdef,phi_cons,d2]
        cases tl with
        | nil =>
          have hgl_eq:(wdef 8 [P,Q]).getLast (by simp [wdef])=d2:=rfl
          have hphiPQ:phi (wdef 8 [P,Q])=4 - 9*(d:ℤ)+(4 - 9*(d2:ℤ)):=by simp [wdef,phi_cons,phi_nil,d,d2]
          by_cases hd2_4:d2<=4
          · have:=hCr15 (by rw [hgl_eq];exact hd2_4);omega
          · omega
        | cons R tl2=>simp at hphi_tl2;omega
    have h9d:9*d<=sc20+4:=by
      have hd_c:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
      rcases hd_c with hd_e | hd_e | hd_e | hd_e | hd_e | hd_e<;>(simp [hd_e] at hthr;omega)
    refine FwdChain.stepPos h128 hek6 hd1 hd6 hPeq hnew hpw ?_ ?_ ?_
    · intro hs0
      by_cases hd1eq:d=1
      · have:=hd1_36 (Or.inl hs0) hd1eq;simp [hd1eq];omega
      · have hd_c:d=2\/d=3\/d=4\/d=5\/d=6:=by omega
        rcases hd_c with hd_e | hd_e | hd_e | hd_e | hd_e<;>(simp [hd_e] at hthr ⊢;omega)
    · intro hs1
      refine ⟨fun hp1=>by simpa [wdef,d] using (hst1_g hs1).1 hp1,
        fun hp0 hf0=>⟨(hst1_g hs1).2 hp0 hf0,fun hd1eq=>hd1_36 (Or.inr hf0) hd1eq⟩,hthr⟩
    · cases PsB' with
      | nil =>
        have hnf2:(if started=0\/f=0 then (if 2<=d then 2 else 1) else (if 2<=d then 2 else f))=2:=by
          by_cases hsf:started=0\/f=0
          · rcases hBex hsf with ⟨x,hx,hx2⟩;simp [wdef] at hx;simp [hsf,show 2<=d by omega]
          · simp only [not_or] at hsf
            have hs1:started=1:=by omega
            by_cases hd2:2<=d
            · simp [hsf.1,hsf.2,hd2]
            · have hf2:f=2:=by
                by_contra hne2;have hf1:f=1:=by omega
                have h2d:=(hst1_g hs1).1 (hf1p hs1 hf1);simp [wdef] at h2d;omega
              simp [hsf.1,hd2,hf2]
        have hnp0:(if (started=0\/f=0)/\d=1 then 1 else 0)=0:=by
          by_cases hsf:started=0\/f=0
          · rcases hBex hsf with ⟨x,hx,hx2⟩;simp [wdef] at hx;simp [show d≠1 by omega]
          · simp [hsf]
        have hsc_eq:sc20+4 - 9*d=Int.toNat (28+Cr - Ak):=by
          have h1:phi (wdef 8 [P])=4 - 9*(d:ℤ):=by simp [wdef,phi_cons,phi_nil,d]
          omega
        rw [hnf2,hnp0,hsc_eq,← hgl]
        simpa using hcont P (hC.pieces_ne P (by simp)) rfl
      | cons Q tl =>
        have hC':IsWChain 8 (P::((Q::tl)++rest)):=hC.infix ⟨[P_prev],[],by simp⟩
        set nf:=if started=0\/f=0 then (if 2<=d then 2 else 1) else (if 2<=d then 2 else f)
        set np01:=if (started=0\/f=0)/\d=1 then 1 else 0
        have hnf_pos:nf≠0:=by
          dsimp only [nf]
          by_cases h1:started=0\/f=0
          · simp only [h1,↓reduceIte];split_ifs<;>omega
          · simp only [h1,↓reduceIte];simp only [not_or] at h1;split_ifs<;>omega
        have hnext:=build_fwd_posBlock (Q::tl) P rest
          ((P.getLast (hC'.pieces_ne P (by simp))).rotate 7) (U++P)
          (sc20+4 - 9*d) nf np01 0 1 Ak Cr hC' (List.cons_ne_nil _ _) rfl hU'
          (fun x hx=>hB6 x (List.mem_cons_of_mem _ hx))
          (fun h=>False.elim (by rcases h with h | h;omega;exact hnf_pos h))
          (fun h=>False.elim (by rcases h with h | h;omega;exact hnf_pos h))
          (fun h=>by omega) (by omega) (by dsimp only [nf];split_ifs<;>omega)
          (fun _=>⟨fun hp1=>by
              have hsf_d1:(started=0\/f=0)/\d=1:=by
                dsimp only [np01] at hp1;split_ifs at hp1 with hc;exact hc
              simpa [wdef] using hu1 [] (wdef 8 tl) (7 - Q.length) (by simp [wdef,d,hsf_d1.2]) rfl hsf_d1.1,
            fun _ hnf0=>absurd hnf0 hnf_pos⟩)
          (fun _ hnf1=>by
            dsimp only [nf,np01] at hnf1 ⊢
            by_cases h1:started=0\/f=0
            · simp only [h1,↓reduceIte,true_and] at hnf1 ⊢
              by_cases hd2:2<=d
              · simp only [hd2,↓reduceIte] at hnf1;cases hnf1
              · have hd1_eq:d=1:=Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hd2)) hd1
                simp [hd1_eq]
            · simp only [h1,↓reduceIte] at hnf1 ⊢
              simp only [not_or] at h1
              by_cases hd2:2<=d
              · simp only [hd2,↓reduceIte] at hnf1;cases hnf1
              · simp only [hd2,↓reduceIte] at hnf1
                have hs1:started=1:=by omega
                have h2d:=(hst1_g hs1).1 (hf1p hs1 hnf1);simp [wdef] at h2d;omega)
          (fun _ hnf2=>by
            dsimp only [nf,np01] at hnf2 ⊢
            by_cases h1:started=0\/f=0
            · simp only [h1,↓reduceIte,true_and] at hnf2 ⊢
              by_cases hd2:2<=d
              · simp [show d≠1 from fun h=>absurd (h▸hd2) (by decide)]
              · simp only [hd2,↓reduceIte] at hnf2;cases hnf2
            · simp only [h1,↓reduceIte,false_and])
          (fun _ _ _ _ _ h=>False.elim (by rcases h with h | h;omega;exact hnf_pos h))
          (by omega) (by rw [Nat.cast_sub h9d];push_cast;omega) hCr19
          (fun hgl4=>hCr15 (by simpa [wdef] using hgl4))
          (fun Plast hne hPl=>by
            have hPl':Plast=(P::Q::tl).getLast (List.cons_ne_nil _ _):=by
              rw [hPl,List.getLast_cons (List.cons_ne_nil _ _)]
            simpa [List.flatten_cons,List.append_assoc] using hcont Plast hne hPl')
        rwa [←hgl]
theorem build_fwdChain_segs :
    ∀ (segs_rem:List (List ℕ × List ℕ)) (r:ℕ) (Z0:List ℕ) (segs:List (List ℕ × List ℕ))
      (P_prev:List (List ℕ)) (Ps:List (List (List ℕ))) (y:List ℕ) (U:List (List ℕ))
      (sc20 zrun started:ℕ) (k:ℕ),
      segs_rem=segs.drop r->segs_rem≠[]->k<=r->r<segs.length →
      (hv:ValidSegs Z0 segs) →
      (hC:IsWChain 8 (P_prev::Ps)) →
      wdef 8 Ps=(segs_rem.map (fun p=>p.1++p.2)).flatten →
      y=(P_prev.getLast (hC.pieces_ne P_prev (by simp))).rotate 7 →
      (∀ w∈Ps.flatten,∀ u∈U,¬ u ~r w) →
      started<=1 →
      (started=0->r=k/\sc20=28) →
      (started=1->k<r/\zrun=(runZ Z0 segs r).length) →
      (sc20:ℤ)=28+segA Z0 segs r - segA Z0 segs k →
      (∀ j,k<j->j ≤ segs.length->segA Z0 segs k - 1 ≤ segA Z0 segs j) →
      (∀ j,k<j->j<segs.length->2 ≤ (runZ Z0 segs j).length->segA Z0 segs k+1 ≤ segA Z0 segs j) →
      (∀ j,k ≤ j->(hjm:j<segs.length) →
        segA Z0 segs k - 19<=segA Z0 segs j+phi (segs[j]'hjm).1 ∧
        ((segs[j]'hjm).1.getLast (hv.segAt hjm).1<=4 →
          segA Z0 segs k - 15<=segA Z0 segs j+phi (segs[j]'hjm).1)) →
      (∀ j ≤ segs.length,segA Z0 segs j ≤ 62) →
      0<=segA Z0 segs k->48<=segA Z0 segs segs.length->segA Z0 segs k<=20 →
      FwdChain y U sc20 0 0 zrun started Ps
  | [],_,_,_,_,_,_,_,_,_,_,_,_,hne,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_=>absurd rfl hne
  | (B,Z)::tl,r,Z0,segs,P_prev,Ps,y,U,sc20,zrun,started,k,
      hdrop,_,hkr,hrm,hv,hC,hwdef,hy,hU,hst_le,hst0,hst1,hsc_eq,hA_lo,hlast,hC_lo,hA62,hAk6,hAm54,hAk20=>by
    have hs_eq:segs[r]'hrm=(B,Z):=by
      have h1:=List.drop_eq_getElem_cons hrm;rw [←hdrop] at h1;exact (List.cons.inj h1).1.symm
    have htl_drop:tl=segs.drop (r+1):=by
      have h1:=List.drop_eq_getElem_cons hrm;rw [←hdrop] at h1;exact (List.cons.inj h1).2
    have hBZ:=hv.seg B Z (hs_eq▸List.getElem_mem hrm)
    simp only [List.map_cons,List.flatten_cons,List.append_assoc] at hwdef
    obtain ⟨PsB,PsZR,hPs1,hwB,hwZR⟩:=list_map_split hwdef
    obtain ⟨PsZ,PsR,hPs2,hwZ,hwR⟩:=list_map_split hwZR
    change wdef 8 PsB=B at hwB;change wdef 8 PsZ=Z at hwZ;change wdef 8 PsR=_ at hwR
    have hPsB_ne:PsB≠[]:=by intro h0;subst h0;exact hBZ.1 (by simpa [wdef] using hwB.symm)
    have hPsZ_len:PsZ.length=Z.length:=by have:=congrArg List.length hwZ;simpa [wdef] using this
    have hPsZ_7:∀ P∈PsZ,P.length=7:=fun P hP=>by
      have h0:7 - P.length∈Z:=hwZ▸List.mem_map.mpr ⟨P,hP,rfl⟩
      have:=hBZ.2.2.2.2.2 _ h0;have:=hC.size_le P (by rw [hPs1,hPs2];simp [hP]);omega
    have hCr_bds:=hC_lo r hkr hrm
    have hCr1:segA Z0 segs k - 19<=segA Z0 segs r+phi B:=by
      have:=hCr_bds.1;rw [hs_eq] at this;exact this
    have hCr2:B.getLast hBZ.1<=4->segA Z0 segs k - 15<=segA Z0 segs r+phi B:=fun hgl4=>by
      have hgl_eq:(segs[r]'hrm).1.getLast (hv.segAt hrm).1=B.getLast hBZ.1:=by
        have h:=congrArg (fun p=>p.1.getLast?) hs_eq
        rw [List.getLast?_eq_some_getLast (hv.segAt hrm).1,List.getLast?_eq_some_getLast hBZ.1] at h
        exact Option.some.inj h
      have h2:=hCr_bds.2 (hgl_eq▸hgl4)
      rw [hs_eq] at h2;exact h2
    set Cr:=segA Z0 segs r+phi B
    have hCr_def:Cr=segA Z0 segs r+phi B:=rfl
    have hA_succ:=segA_succ (Z0:=Z0) (segs:=segs) (r:=r) hrm
    have hA_succ':segA Z0 segs (r+1)=Cr+4*(Z.length:ℤ):=by
      rw [hA_succ,hs_eq,phi_zeros hBZ.2.2.2.2.2,hCr_def]
    have hA_r62:=hA62 r (by omega);have hA_r1_62:=hA62 (r+1) (by omega)
    have hsc128:sc20<128:=by omega
    have huB:∀ a b z,wdef 8 PsB=a++1::z::b->a=[]->(started=0\/(0:ℕ)=0)->2 ≤ z:=by
      intro a b z hB ha _
      subst ha;rw [List.nil_append] at hB
      have hflat_eq:flatSegs Z0 segs=flatSegs Z0 (segs.take r)++(B++Z++(tl.map (fun p=>p.1++p.2)).flatten):=by
        have h1:flatSegs Z0 segs=flatSegs Z0 (segs.take r++(B,Z)::tl):=by rw [hdrop,List.take_append_drop]
        rw [h1,flatSegs_append];simp [List.append_assoc]
      have hprev_z:∃ L1,flatSegs Z0 (segs.take r)=L1++[0]:=by
        cases r with
        | zero =>
          have hz1:=hv.z0_1
          obtain ⟨t0,ht0⟩:=(ChainC.zeros_forms (by intro h;simp [h] at hz1) hv.z0_z).2
          exact ⟨t0,by simp [flatSegs,ht0]⟩
        | succ r' =>
          have hs':=hv.segAt (r:=r') (by omega)
          have hz1:=hs'.2.2.2.1
          obtain ⟨t0,ht0⟩:=(ChainC.zeros_forms (by intro h;simp [h] at hz1) hs'.2.2.2.2.2).2
          rw [List.take_succ_eq_append_getElem (by omega),flatSegs_append]
          simp only [List.map_singleton,List.flatten_singleton]
          exact ⟨flatSegs Z0 (segs.take r')++(segs[r']'(by omega)).1++t0,by rw [ht0];simp [List.append_assoc]⟩
      obtain ⟨L1,hL1⟩:=hprev_z
      exact hv.uRule L1 (b++Z++(tl.map (fun p=>p.1++p.2)).flatten) z
        (by rw [hflat_eq,hL1,← hwB,hB];simp [List.append_assoc])
    rw [hPs1] at hC hU ⊢
    refine build_fwd_posBlock PsB P_prev PsZR y U sc20 0 0 zrun started (segA Z0 segs k) Cr hC hPsB_ne hy hU
      (by rw [hwB];exact hBZ.2.1) (fun _=>by rw [hwB];exact hBZ.2.2.1) (fun _=>rfl)
      (fun hs0=>(hst0 hs0).2) hst_le (by omega)
      (fun hs1=>⟨fun h=>by omega,fun _ _=>by
        rcases hst1 hs1 with ⟨hkr',hzr⟩
        by_cases hz2:2<=zrun
        · have:=hlast r hkr' hrm (hzr▸hz2);simp [hz2];omega
        · have:=hA_lo r hkr' (by omega);simp [hz2];omega⟩)
      (fun _ h=>by omega) (fun _ h=>by omega) huB hsc128 (by rw [hwB];omega) hCr1
      (fun hgl4=>hCr2 (by convert hgl4 using 1;simp [hwB])) (fun PB hPBne hPB=>?_)
    have hPsB_sp:PsB=PsB.dropLast++[PB]:=by rw [hPB];exact (List.dropLast_append_getLast hPsB_ne).symm
    have hCZ:IsWChain 8 (PB::(PsZ++PsR)):=
      hC.infix ⟨P_prev::PsB.dropLast,[],by rw [hPs2,hPsB_sp];simp [List.append_assoc]⟩
    have hUZ:∀ w∈(PsZ++PsR).flatten,∀ u∈U++PsB.flatten,¬ u ~r w:=by
      intro w hw u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact hU w (by rw [List.flatten_append,hPs2];exact List.mem_append_right _ hw) u h1
      · have hcls:=List.pairwise_append.mp (by simpa [List.flatten_cons,List.flatten_append] using
          (List.pairwise_append.mp (by simpa [List.flatten_cons] using hC.classes)).2.1)
        exact hcls.2.2 u h2 w (hPs2.symm▸hw)
    have hCr_toNat:(Int.toNat (28+Cr - segA Z0 segs k):ℤ)=28+Cr - segA Z0 segs k:=by omega
    rw [hPs2]
    refine build_fwd_zeroBlock PsZ PB PsR ((PB.getLast hPBne).rotate 7) (U++PsB.flatten)
      (Int.toNat (28+Cr - segA Z0 segs k)) 2 0 hCZ rfl hUZ hPsZ_7 (fun h=>by omega)
      (by omega) (by rw [hPsZ_len];omega) (by rw [hPsZ_len];omega) (fun PZ hPZne hPZ=>?_)
    cases tl with
    | nil =>
      have hR_nil:PsR=[]:=by cases PsR with | nil=>rfl | cons _ _=>simp [wdef] at hwR
      subst hR_nil
      have hrm1:r+1=segs.length:=by
        have:=congrArg List.length htl_drop;simp at this;omega
      have hPsZ_ne:PsZ≠[]:=by intro h0;rw [h0] at hPsZ_len;simp at hPsZ_len;omega
      simp only [hPsZ_ne,↓reduceIte]
      refine FwdChain.done ?_ ?_
      · rw [hPsZ_len];rw [hrm1] at hA_succ';omega
      · rw [hPsZ_len];omega
    | cons s_next tl' =>
      have hPsZ_ne:PsZ≠[]:=by intro h0;rw [h0] at hPsZ_len;simp at hPsZ_len;omega
      simp only [hPsZ_ne,↓reduceIte]
      have hPZ_sp:PsZ=PsZ.dropLast++[PZ]:=by
        rw [hPZ,List.getLast_cons hPsZ_ne];exact (List.dropLast_append_getLast hPsZ_ne).symm
      have hCR:IsWChain 8 (PZ::PsR):=
        hCZ.infix ⟨PB::PsZ.dropLast,[],by rw [hPZ_sp];simp [List.append_assoc]⟩
      have hUR:∀ w∈PsR.flatten,∀ u∈(U++PsB.flatten)++PsZ.flatten,¬ u ~r w:=by
        intro w hw u hu
        rcases List.mem_append.mp hu with h1 | h2
        · exact hUZ w (by simp [hw]) u h1
        · have hcls:=List.pairwise_append.mp (by simpa [List.flatten_cons,List.flatten_append] using
            (List.pairwise_append.mp (by simpa [List.flatten_cons] using hCZ.classes)).2.1)
          exact hcls.2.2 u h2 w hw
      have hr1m:r+1<segs.length:=by
        have:=congrArg List.length htl_drop;simp at this;omega
      have hrun1:(runZ Z0 segs (r+1)).length=Z.length:=by
        rw [runZ_succ hrm,hs_eq]
      exact build_fwdChain_segs (s_next::tl') (r+1) Z0 segs PZ PsR
        ((PZ.getLast hPZne).rotate 7) ((U++PsB.flatten)++PsZ.flatten)
        (Int.toNat (28+Cr - segA Z0 segs k)+4*PsZ.length) (0+PsZ.length) 1 k
        htl_drop (List.cons_ne_nil _ _) (by omega) hr1m hv hCR hwR rfl hUR (by omega)
        (fun h=>by omega) (fun _=>⟨by omega,by rw [Nat.zero_add,hPsZ_len,hrun1]⟩)
        (by rw [Nat.cast_add,hCr_toNat,Nat.cast_mul,hPsZ_len];omega)
        hA_lo hlast hC_lo hA62 hAk6 hAm54 hAk20
theorem build_bw_zeroBlock :
    ∀ (PsZ:List (List (List ℕ))) (P_prev:List (List ℕ)) (rest:List (List (List ℕ)))
      (y:List ℕ) (U:List (List ℕ)) (sc20 dAcc f zrun started:ℕ)
      (hC:IsWChain 8 (P_prev::(PsZ++rest))),
      y=(P_prev.getLast (hC.pieces_ne P_prev (by simp))).rotate 7 →
      (∀ w∈(PsZ++rest).flatten,∀ u∈U,¬ u ~r w) →
      (∀ P∈PsZ,P.length=7) →
      (1<=zrun->P_prev.length=7) →
      f≠1->zrun+PsZ.length<=5->sc20+4*PsZ.length<128 →
      (∀ (Plast:List (List ℕ)) (hne:Plast≠[]),
        Plast=(P_prev::PsZ).getLast (List.cons_ne_nil _ _) →
        BwChain ((Plast.getLast hne).rotate 7) (U++PsZ.flatten) (sc20+4*PsZ.length) dAcc
          (if PsZ=[] then f else 0) (zrun+PsZ.length) started rest) →
      BwChain y U sc20 dAcc f zrun started (PsZ++rest)
  | [],P_prev,rest,y,U,sc20,dAcc,f,zrun,started,hC,hy,_,_,_,_,_,_,hcont=>by
    subst hy;simpa using hcont P_prev (hC.pieces_ne P_prev (by simp)) rfl
  | P::PsZ',P_prev,rest,y,U,sc20,dAcc,f,zrun,started,hC,hy,hU,h7,hprev7,hf1,hz5,h128,hcont=>by
    subst hy
    have hP7:P.length=7:=h7 P List.mem_cons_self
    obtain ⟨ek,hek6,hPeq,hnew,hpw,hgl,hU',hs5⟩:=step_piece_geom hC hU
    simp only [hP7,Nat.sub_self,Nat.sub_zero] at hPeq hgl
    refine BwChain.step0 (by simp at h128;omega) hek6 hPeq hnew hpw
      (fun hz1=>hs5 (hprev7 hz1) hP7) hf1 (by simp at hz5;omega) ?_
    have hC':IsWChain 8 (P::(PsZ'++rest)):=hC.infix ⟨[P_prev],[],by simp⟩
    have hnext:=build_bw_zeroBlock PsZ' P rest
      ((P.getLast (hC'.pieces_ne P (by simp))).rotate 7) (U++P) (sc20+4) dAcc 0 (zrun+1) started hC' rfl
      hU' (fun Q hQ=>h7 Q (List.mem_cons_of_mem _ hQ)) (fun _=>hP7)
      (by omega) (by simp at hz5;omega) (by simp at h128;omega) (fun Plast hne hPl=>by
        have hPl':Plast=(P_prev::P::PsZ').getLast (List.cons_ne_nil _ _):=by
          rw [hPl,List.getLast_cons (List.cons_ne_nil _ _)]
        have hc:=hcont Plast hne hPl'
        simp only [List.length_cons,List.flatten_cons,
          show sc20+4*(PsZ'.length+1)=sc20+4+4*PsZ'.length by omega,
          show zrun+(PsZ'.length+1)=zrun+1+PsZ'.length by omega,
          show (P::PsZ'=[])<->False by simp,↓reduceIte] at hc
        simpa [show (if PsZ'=[] then 0 else 0)=0 by split_ifs<;>rfl] using hc)
    rwa [←hgl]
theorem build_bw_posBlock :
    ∀ (PsB:List (List (List ℕ))) (P_prev:List (List ℕ)) (rest:List (List (List ℕ)))
      (y:List ℕ) (U:List (List ℕ)) (sc20 dAcc f zrun started:ℕ) (Am Ar0 Ar1:ℤ)
      (hC:IsWChain 8 (P_prev::(PsB++rest))) (hneB:PsB≠[]),
      y=(P_prev.getLast (hC.pieces_ne P_prev (by simp))).rotate 7 →
      (∀ w∈(PsB++rest).flatten,∀ u∈U,¬ u ~r w) →
      (∀ x∈wdef 8 PsB,1 ≤ x/\x ≤ 6) →
      (f ≤ 1->∃ x∈wdef 8 PsB,2 ≤ x) →
      f<=2 →
      (f=0->started=1->(if zrun=5 then 38 else if zrun=4 then 34 else 32)<=sc20 ∧
        ((wdef 8 PsB).head (by simp [wdef,hneB])=1->41<=sc20+4)) →
      sc20<128 →
      (sc20:ℤ)+phi (wdef 8 PsB)=20+Am - Ar0 →
      54<=Am->Ar0<=56 →
      (∀ (Plast:List (List ℕ)) (hne:Plast≠[]),
        Plast=PsB.getLast hneB →
        BwChain ((Plast.getLast hne).rotate 7) (U++PsB.flatten) (Int.toNat (20+Am - Ar0))
          (dAcc+(wdef 8 PsB).sum) 2 0 1 rest) →
      BwChain y U sc20 dAcc f zrun started (PsB++rest)
  | [],_,_,_,_,_,_,_,_,_,_,_,_,_,hne,_,_,_,_,_,_,_,_,_,_,_=>absurd rfl hne
  | P::PsB',P_prev,rest,y,U,sc20,dAcc,f,zrun,started,Am,Ar0,Ar1,hC,_,hy,hU,hB6,
      hBex,hf_le,hf0_g,h128,hsum,hAm54,hAr0,hcont=>by
    subst hy
    set d:=7 - P.length
    have hd6':=hB6 d (by simp [wdef,d])
    have hd1:1<=d:=hd6'.1;have hd6:d<=6:=hd6'.2
    obtain ⟨ek,hek6,hPeq,hnew,hpw,hgl,hU',_⟩:=step_piece_geom hC hU
    have hphi_cons:phi (wdef 8 (P::PsB'))=4 - 9*(d:ℤ)+phi (wdef 8 PsB'):=by
      simp [wdef,phi_cons,d]
    have hphi_tl:phi (wdef 8 PsB')<=0:=by
      have h1:phi (wdef 8 PsB')<=-5*((wdef 8 PsB').length:ℤ):=
        phi_pos_le (fun x hx=>(hB6 x (List.mem_cons_of_mem _ hx)).1)
      have h2:(0:ℤ)<=((wdef 8 PsB').length:ℤ):=Int.natCast_nonneg _;omega
    have h18_next:(18:ℤ)<=(sc20:ℤ)+4 - 9*(d:ℤ):=by omega
    have hthr:(if d=1 then 27 else if d=2 then 36 else if d=3 then 45 else if d=4 then 54 else if d=5 then 63 else 72)<=sc20+4:=by
      have hd_c:d=1\/d=2\/d=3\/d=4\/d=5\/d=6:=by omega
      rcases hd_c with hd_e | hd_e | hd_e | hd_e | hd_e | hd_e<;>(simp [hd_e];omega)
    have h9d:9*d<=sc20+4:=by omega
    refine BwChain.stepPos h128 hek6 hd1 hd6 hPeq hnew hpw
      (fun hf0 hs1=>⟨(hf0_g hf0 hs1).1,fun hd1eq=>(hf0_g hf0 hs1).2 (by simpa [wdef,d] using hd1eq)⟩) hthr ?_
    cases PsB' with
    | nil =>
      have hnf2:(if f=0 then (if 2<=d then 2 else 1) else (if 2<=d then 2 else f))=2:=by
        by_cases hf1:f<=1
        · rcases hBex hf1 with ⟨x,hx,hx2⟩;simp [wdef] at hx;split_ifs<;>omega
        · have hf2:f=2:=by omega
          split_ifs<;>omega
      have hsc_eq:sc20+4 - 9*d=Int.toNat (20+Am - Ar0):=by
        have h1:phi (wdef 8 [P])=4 - 9*(d:ℤ):=by simp [wdef,phi_cons,phi_nil,d]
        omega
      rw [hnf2,hsc_eq,← hgl]
      simpa [wdef,d] using hcont P (hC.pieces_ne P (by simp)) rfl
    | cons Q tl =>
      have hC':IsWChain 8 (P::((Q::tl)++rest)):=hC.infix ⟨[P_prev],[],by simp⟩
      set nf:=if f=0 then (if 2<=d then 2 else 1) else (if 2<=d then 2 else f)
      have hnext:=build_bw_posBlock (Q::tl) P rest
        ((P.getLast (hC'.pieces_ne P (by simp))).rotate 7) (U++P)
        (sc20+4 - 9*d) (dAcc+d) nf 0 1 Am Ar0 Ar1 hC' (List.cons_ne_nil _ _) rfl hU'
        (fun x hx=>hB6 x (List.mem_cons_of_mem _ hx))
        (fun hnf1=>by
          have hf1:f<=1:=by dsimp only [nf] at hnf1;split_ifs at hnf1<;>omega
          have hd1_eq:d=1:=by dsimp only [nf] at hnf1;split_ifs at hnf1<;>omega
          rcases hBex hf1 with ⟨x,hx,hx2⟩
          simp only [wdef,List.map_cons,List.mem_cons] at hx
          rcases hx with hxd | hxt
          · change x=d at hxd;omega
          · exact ⟨x,by simpa [wdef] using hxt,hx2⟩)
        (by dsimp only [nf];split_ifs<;>omega)
        (fun hnf0 _=>by dsimp only [nf] at hnf0;split_ifs at hnf0;all_goals omega)
        (by omega) (by rw [Nat.cast_sub h9d];push_cast;omega) hAm54 hAr0
        (fun Plast hne hPl=>by
          have hPl':Plast=(P::Q::tl).getLast (List.cons_ne_nil _ _):=by
            rw [hPl,List.getLast_cons (List.cons_ne_nil _ _)]
          simpa [List.flatten_cons,List.append_assoc,wdef,d,Nat.add_assoc] using hcont Plast hne hPl')
      rwa [←hgl]
def bwRemDef (Z0:List ℕ) (segs:List (List ℕ × List ℕ)):ℕ->List ℕ
  | 0=>[]
  | r+1=>(segs.getD r ([],[])).1.reverse++(runZ Z0 segs r).reverse++bwRemDef Z0 segs r
theorem runZ_append_bwRemDef (Z0:List ℕ) (segs:List (List ℕ × List ℕ)) :
    ∀ r ≤ segs.length,(runZ Z0 segs r).reverse++bwRemDef Z0 segs r=(flatSegs Z0 (segs.take r)).reverse
  | 0,_=>by simp [runZ,bwRemDef,flatSegs]
  | r+1,hr=>by
    rw [List.take_succ_eq_append_getElem (by omega),flatSegs_append,List.reverse_append]
    simp only [List.map_singleton,List.flatten_singleton,List.reverse_append,bwRemDef,
      runZ_succ (show r<segs.length by omega),getD_eq_getElem0 _ _ (show r<segs.length by omega),List.append_assoc]
    rw [←runZ_append_bwRemDef Z0 segs r (by omega)]
theorem bwRemDef_sum (Z0:List ℕ) (segs:List (List ℕ × List ℕ)) (hv:ValidSegs Z0 segs) :
    ∀ r ≤ segs.length,(bwRemDef Z0 segs r).sum=(flatSegs Z0 (segs.take r)).sum:=fun r hr=>by
  have h1:=congrArg List.sum (runZ_append_bwRemDef Z0 segs r hr)
  rw [List.sum_append,List.sum_reverse,List.sum_reverse] at h1
  have hz:(runZ Z0 segs r).sum=0:=ChainC.sum_eq_zero_of_zeros _ (by
    by_cases hr0:r=0
    · subst hr0;simpa [runZ] using hv.z0_z
    · rw [runZ_pos (by omega) hr];exact (hv.segAt (r:=r - 1) (by omega)).2.2.2.2.2)
  omega
theorem build_bwChain_segs :
    ∀ (r:ℕ) (Z0:List ℕ) (segs:List (List ℕ × List ℕ))
      (P_prev:List (List ℕ)) (Ps:List (List (List ℕ))) (y:List ℕ) (U:List (List ℕ))
      (sc20 dAcc zrun started:ℕ) (hrm:r<segs.length)
      (hv:ValidSegs Z0 segs) (hC:IsWChain 8 (P_prev::Ps)),
      wdef 8 Ps=bwRemDef Z0 segs r →
      y=(P_prev.getLast (hC.pieces_ne P_prev (by simp))).rotate 7 →
      (∀ w∈Ps.flatten,∀ u∈U,¬ u ~r w) →
      (started=1->(hr1:1<=r)->zrun=(runZ Z0 segs r).length ∧
        (if zrun=5 then 38 else if zrun=4 then 34 else 32)<=sc20 ∧
        ((segs[r - 1]'(by omega)).1.getLast (hv.segAt (r:=r - 1) (by omega)).1=1->41<=sc20+4)) →
      (sc20:ℤ)=20+segA Z0 segs segs.length - segA Z0 segs r+4*((runZ Z0 segs r).length:ℤ) →
      dAcc+(bwRemDef Z0 segs r).sum=(flatSegs Z0 segs).sum →
      (∀ j<segs.length,segA Z0 segs j ≤ 56) →
      (∀ j,1 ≤ j->j<segs.length->segA Z0 segs segs.length - segA Z0 segs j+4*((runZ Z0 segs j).length:ℤ) ≤ 56) →
      54<=segA Z0 segs segs.length->segA Z0 segs segs.length<=62 →
      BwViol (Int.toNat (20+segA Z0 segs segs.length)) (flatSegs Z0 segs).sum →
      BwChain y U sc20 dAcc 0 zrun started Ps
  | 0,Z0,segs,_,Ps,y,U,sc20,dAcc,zrun,started,_,hv,_,hwdef,_,_,_,hsc_eq,hdsum,_,_,hAm54,hAm62,hviol=>by
    have hnil:Ps=[]:=by cases Ps with | nil=>rfl | cons _ _=>simp [bwRemDef,wdef] at hwdef
    subst hnil
    simp only [bwRemDef,List.sum_nil,Nat.add_zero] at hdsum
    rw [segA_zero,phi_zeros hv.z0_z] at hsc_eq
    simp only [runZ,↓reduceIte] at hsc_eq
    have hsc_end:sc20=Int.toNat (20+segA Z0 segs segs.length):=by omega
    rw [hsc_end,hdsum];exact BwChain.done (by omega) hviol
  | r'+1,Z0,segs,P_prev,Ps,y,U,sc20,dAcc,zrun,started,hrm,hv,hC,hwdef,hy,hU,
      hst1,hsc_eq,hdsum,hA56,hSuf56,hAm54,hAm62,hviol=>by
    have hs:=hv.segAt (r:=r') (by omega)
    set B:=(segs[r']'(by omega)).1;set Z:=(segs[r']'(by omega)).2
    have hZprev_props:1 ≤ (runZ Z0 segs r').length/\(runZ Z0 segs r').length ≤ 5/\∀ z∈runZ Z0 segs r',z=0:=by
      by_cases hr0:r'=0
      · subst hr0;simpa [runZ] using ⟨hv.z0_1,hv.z0_5,hv.z0_z⟩
      · rw [runZ_pos (by omega) (by omega)];have hs0:=hv.segAt (r:=r' - 1) (by omega)
        exact ⟨hs0.2.2.2.1,hs0.2.2.2.2.1,hs0.2.2.2.2.2⟩
    have hrun1:runZ Z0 segs (r'+1)=Z:=runZ_succ (by omega)
    simp only [bwRemDef,getD_eq_getElem0 _ _ (show r'<segs.length by omega),List.append_assoc] at hwdef hdsum
    obtain ⟨PsB,PsZR,hPs1,hwB,hwZR⟩:=list_map_split hwdef
    obtain ⟨PsZ,PsR,hPs2,hwZ,hwR⟩:=list_map_split hwZR
    change wdef 8 PsB=B.reverse at hwB;change wdef 8 PsZ=(runZ Z0 segs r').reverse at hwZ;change wdef 8 PsR=_ at hwR
    have hPsB_ne:PsB≠[]:=by intro h0;subst h0;exact hs.1 (by simpa [wdef] using hwB.symm)
    have hPsZ_len:PsZ.length=(runZ Z0 segs r').length:=by have:=congrArg List.length hwZ;simpa [wdef] using this
    have hPsZ_7:∀ P∈PsZ,P.length=7:=fun P hP=>by
      have h0:7 - P.length∈runZ Z0 segs r':=List.mem_reverse.mp (hwZ▸List.mem_map.mpr ⟨P,hP,rfl⟩)
      have:=hZprev_props.2.2 _ h0;have:=hC.size_le P (by rw [hPs1,hPs2];simp [hP]);omega
    have hA_succ:=segA_succ (Z0:=Z0) (segs:=segs) (r:=r') (by omega)
    rw [phi_zeros hs.2.2.2.2.2] at hA_succ
    have hA_succ':segA Z0 segs (r'+1)=segA Z0 segs r'+phi B+4*(Z.length:ℤ):=hA_succ
    have hAr0_56:=hA56 r' (by omega)
    have hSuf:=hSuf56 (r'+1) (by omega) hrm
    have hsc128:sc20<128:=by omega
    have hphi_rev:phi B.reverse=phi B:=by unfold phi;simp [List.sum_reverse]
    have hB_hd_eq:B.reverse.head (by simp [hs.1])=B.getLast hs.1:=List.head_reverse _
    rw [hPs1] at hC hU ⊢
    refine build_bw_posBlock PsB P_prev PsZR y U sc20 dAcc 0 zrun started (segA Z0 segs segs.length)
      (segA Z0 segs r') (segA Z0 segs (r'+1)) hC hPsB_ne hy hU
      (fun x hx=>hs.2.1 x (List.mem_reverse.mp (hwB▸hx)))
      (fun _=>let ⟨x,hx,hx2⟩:=hs.2.2.1;⟨x,hwB.symm▸List.mem_reverse.mpr hx,hx2⟩)
      (by omega)
      (fun _ hs1=>by
        rcases hst1 hs1 (by omega) with ⟨_,hsc_g,hd1_g⟩
        refine ⟨hsc_g,fun hhd=>hd1_g ?_⟩
        have hhd_eq:(wdef 8 PsB).head (by simp [wdef,hPsB_ne])=B.getLast hs.1:=by
          rw [←hB_hd_eq]
          have h:=congrArg List.head? hwB
          rw [List.head?_eq_some_head (by simp [wdef,hPsB_ne]),List.head?_eq_some_head (by simp [hs.1])] at h
          exact Option.some.inj h
        change B.getLast hs.1=1;omega)
      hsc128 (by rw [hwB,hphi_rev];rw [hrun1] at hsc_eq;omega) hAm54 hAr0_56 (fun PB hPBne hPB=>?_)
    have hPsB_sp:PsB=PsB.dropLast++[PB]:=by rw [hPB];exact (List.dropLast_append_getLast hPsB_ne).symm
    have hCZ:IsWChain 8 (PB::(PsZ++PsR)):=
      hC.infix ⟨P_prev::PsB.dropLast,[],by rw [hPs2,hPsB_sp];simp [List.append_assoc]⟩
    have hUZ:∀ w∈(PsZ++PsR).flatten,∀ u∈U++PsB.flatten,¬ u ~r w:=by
      intro w hw u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact hU w (by rw [List.flatten_append,hPs2];exact List.mem_append_right _ hw) u h1
      · have hcls:=List.pairwise_append.mp (by simpa [List.flatten_cons,List.flatten_append] using
          (List.pairwise_append.mp (by simpa [List.flatten_cons] using hC.classes)).2.1)
        exact hcls.2.2 u h2 w (hPs2.symm▸hw)
    have hsc_mid:(Int.toNat (20+segA Z0 segs segs.length - segA Z0 segs r'):ℤ) =
        20+segA Z0 segs segs.length - segA Z0 segs r':=by omega
    have hsc_after_Z_lt:Int.toNat (20+segA Z0 segs segs.length - segA Z0 segs r')+4*PsZ.length<128:=by
      rw [hPsZ_len]
      cases r' with
      | zero=>rw [segA_zero,phi_zeros hv.z0_z] at hsc_mid ⊢;simp [runZ] at *;omega
      | succ r''=>have:=hSuf56 (r''+1) (by omega) (by omega);omega
    rw [hPs2]
    refine build_bw_zeroBlock PsZ PB PsR ((PB.getLast hPBne).rotate 7) (U++PsB.flatten)
      (Int.toNat (20+segA Z0 segs segs.length - segA Z0 segs r')) (dAcc+(wdef 8 PsB).sum) 2 0 1
      hCZ rfl hUZ hPsZ_7 (fun h=>by omega) (by omega) (by rw [hPsZ_len];omega) hsc_after_Z_lt
      (fun PZ hPZne hPZ=>?_)
    have hPsZ_ne:PsZ≠[]:=by intro h0;rw [h0] at hPsZ_len;simp at hPsZ_len;omega
    simp only [hPsZ_ne,↓reduceIte,Nat.zero_add]
    have hPZ_sp:PsZ=PsZ.dropLast++[PZ]:=by
      rw [hPZ,List.getLast_cons hPsZ_ne];exact (List.dropLast_append_getLast hPsZ_ne).symm
    have hCR:IsWChain 8 (PZ::PsR):=
      hCZ.infix ⟨PB::PsZ.dropLast,[],by rw [hPZ_sp];simp [List.append_assoc]⟩
    have hUR:∀ w∈PsR.flatten,∀ u∈(U++PsB.flatten)++PsZ.flatten,¬ u ~r w:=by
      intro w hw u hu
      rcases List.mem_append.mp hu with h1 | h2
      · exact hUZ w (by simp [hw]) u h1
      · have hcls:=List.pairwise_append.mp (by simpa [List.flatten_cons,List.flatten_append] using
          (List.pairwise_append.mp (by simpa [List.flatten_cons] using hCZ.classes)).2.1)
        exact hcls.2.2 u h2 w hw
    have hZsum0:(runZ Z0 segs r').sum=0:=ChainC.sum_eq_zero_of_zeros _ hZprev_props.2.2
    have hdsum':dAcc+(wdef 8 PsB).sum+(bwRemDef Z0 segs r').sum=(flatSegs Z0 segs).sum:=by
      rw [hwB,List.sum_reverse]
      change dAcc+(B.reverse++((runZ Z0 segs r').reverse++bwRemDef Z0 segs r')).sum=_ at hdsum
      simp only [List.sum_append,List.sum_reverse,hZsum0,Nat.zero_add] at hdsum;omega
    exact build_bwChain_segs r' Z0 segs PZ PsR ((PZ.getLast hPZne).rotate 7) ((U++PsB.flatten)++PsZ.flatten)
      (Int.toNat (20+segA Z0 segs segs.length - segA Z0 segs r')+4*PsZ.length)
      (dAcc+(wdef 8 PsB).sum) PsZ.length 1 (by omega) hv hCR hwR rfl hUR
      (fun _ hr'1=>by
        have hAr':=hA56 r' (by omega);have hAr'':=hA56 (r' - 1) (by omega)
        have hs0:=hv.segAt (r:=r' - 1) (by omega)
        have hstep0:=segA_succ (Z0:=Z0) (segs:=segs) (r:=r' - 1) (by omega)
        have hEq0:r' - 1+1=r':=by omega
        rw [hEq0,phi_zeros hs0.2.2.2.2.2] at hstep0
        have hrun_r':runZ Z0 segs r'=(segs[r' - 1]'(by omega)).2:=runZ_pos hr'1 (by omega)
        have hB0_ex:=phi_pos_excess (fun x hx=>(hs0.2.1 x hx).1) hs0.2.2.1
        refine ⟨hPsZ_len,?_,?_⟩
        · rw [hPsZ_len,hrun_r'] at *;split_ifs<;>omega
        · intro hgl1
          obtain ⟨B0i,hB0i⟩:∃ B0i,(segs[r' - 1]'(by omega)).1=B0i++[1]:=
            ⟨(segs[r' - 1]'(by omega)).1.dropLast,by have h:=List.dropLast_append_getLast hs0.1;rw [hgl1] at h;exact h.symm⟩
          have hB0_19:=hB0i▸phi_pos_last1 (hB0i▸fun x hx=>(hs0.2.1 x hx).1) (hB0i▸hs0.2.2.1)
          rw [hPsZ_len,hrun_r'] at *;omega)
      (by rw [Nat.cast_add,hsc_mid,Nat.cast_mul,hPsZ_len];omega)
      hdsum' hA56 hSuf56 hAm54 hAm62 hviol
theorem n8_wchain_line1_zone :
    ∀ (n:ℕ) (L:List (List (List ℕ))) (Z0:List ℕ) (segs:List (List ℕ × List ℕ)),
      (flatSegs Z0 segs).length<=n →
      IsWChain 8 L->wdef 8 L=flatSegs Z0 segs->ValidSegs Z0 segs →
      let M:=flatSegs Z0 segs
      phi M<=56/\(105<=M.sum->phi M<=54)/\(111<=M.sum->phi M<=53):=by
  intro n;induction n using Nat.strongRecOn with
  | ind n ih =>
    intro L Z0 segs hlen hL hdef hv
    by_contra hnot
    have hviol_phi:57<=phi (flatSegs Z0 segs) ∨
        (105<=(flatSegs Z0 segs).sum/\55<=phi (flatSegs Z0 segs)) ∨
        (111<=(flatSegs Z0 segs).sum/\54<=phi (flatSegs Z0 segs)):=by
      by_cases h1:phi (flatSegs Z0 segs)<=56
      · by_cases h2:105<=(flatSegs Z0 segs).sum->phi (flatSegs Z0 segs)<=54
        · by_cases h3:111<=(flatSegs Z0 segs).sum->phi (flatSegs Z0 segs)<=53
          · exact False.elim (hnot ⟨h1,h2,h3⟩)
          · have ⟨ha,hb⟩:=Classical.not_imp.mp h3;exact Or.inr (Or.inr ⟨ha,by omega⟩)
        · have ⟨ha,hb⟩:=Classical.not_imp.mp h2;exact Or.inr (Or.inl ⟨ha,by omega⟩)
      · exact Or.inl (by omega)
    have hAm54:54<=segA Z0 segs segs.length:=by
      rw [segA_full];rcases hviol_phi with h | ⟨_,h⟩ | ⟨_,h⟩<;>omega
    obtain ⟨hm2,k,hkm,hk2,hAk20,hlast⟩:=exists_last_min hv (by omega)
    have hA56:∀ j<segs.length,segA Z0 segs j ≤ 56:=fun j hj=>by
      cases j with
      | zero=>rw [segA_zero,phi_zeros hv.z0_z];have:=hv.z0_5;omega
      | succ j' =>
        have hflat_eq:flatSegs Z0 segs=flatSegs Z0 (segs.take (j'+1)) ++
            ((segs.drop (j'+1)).map (fun p=>p.1++p.2)).flatten:=by
          rw [←flatSegs_append,List.take_append_drop]
        obtain ⟨L1,L2,hLsp,hw1,_⟩:=list_map_split (hdef.trans hflat_eq)
        have hlt:(flatSegs Z0 (segs.take (j'+1))).length<n:=by
          have h1:=congrArg List.length hflat_eq
          have hdrop_ne:segs.drop (j'+1)≠[]:=by intro h;have:=congrArg List.length h;simp at this;omega
          obtain ⟨⟨B,Z⟩,tl,hdt⟩:=List.exists_cons_of_ne_nil hdrop_ne
          have hs:=hv.seg B Z (List.mem_of_mem_drop (by rw [hdt];exact List.mem_cons_self))
          have hpos:0<((segs.drop (j'+1)).map (fun p=>p.1++p.2)).flatten.length:=by
            rw [hdt];simp;have:=List.length_pos_of_ne_nil hs.1;omega
          rw [List.length_append] at h1;omega
        exact (ih _ hlt L1 Z0 (segs.take (j'+1)) (le_refl _) (hL.infix ⟨[],L2,by simp [hLsp]⟩)
          hw1 (validSegs_take hv (by omega) (by omega))).1
    have hSuf56:∀ j,1 ≤ j->j<segs.length →
        segA Z0 segs segs.length - segA Z0 segs j+4*((runZ Z0 segs j).length:ℤ)<=56:=fun j hj1 hjm=>by
      have hsp:=segs_split_at segs hj1 (by omega)
      have hflat_eq:flatSegs Z0 segs=(flatSegs Z0 (segs.take (j - 1))++(segs[j - 1]'(by omega)).1) ++
          flatSegs (segs[j - 1]'(by omega)).2 (segs.drop j):=by
        conv_lhs=>rw [hsp]
        rw [flatSegs_append,flatSegs_append];simp [flatSegs,List.append_assoc]
      obtain ⟨L1,L2,hLsp,_,hw2⟩:=list_map_split (hdef.trans hflat_eq)
      have hlt:(flatSegs (segs[j - 1]'(by omega)).2 (segs.drop j)).length<n:=by
        have h1:=congrArg List.length hflat_eq
        rw [List.length_append,List.length_append] at h1
        have:1<=(flatSegs Z0 (segs.take (j - 1))).length:=by unfold flatSegs;simp;have:=hv.z0_1;omega
        omega
      have hres:=(ih _ hlt L2 _ (segs.drop j) (le_refl _) (hL.infix ⟨L1,[],by simp [hLsp]⟩)
        hw2 (validSegs_drop hv hj1 hjm)).1
      rw [segA_suffix (Z0:=Z0) hj1 hjm] at hres
      have hrun_eq:runZ Z0 segs j=(segs[j - 1]'(by omega)).2:=runZ_pos hj1 (by omega)
      have hs:=hv.segAt (r:=j - 1) (by omega)
      rw [phi_zeros hs.2.2.2.2.2] at hres;rw [hrun_eq];exact hres
    have hAm62:segA Z0 segs segs.length<=62:=by
      have hstep:=segA_succ (Z0:=Z0) (segs:=segs) (r:=segs.length - 1) (by omega)
      have hEq:segs.length - 1+1=segs.length:=by omega
      rw [hEq] at hstep
      have hs:=hv.segAt (r:=segs.length - 1) (by omega)
      have hB:=phi_pos_excess (fun x hx=>(hs.2.1 x hx).1) hs.2.2.1
      rw [phi_zeros hs.2.2.2.2.2] at hstep;have:=hA56 (segs.length - 1) (by omega);omega
    have hA62:∀ j ≤ segs.length,segA Z0 segs j ≤ 62:=fun j hj=>by
      by_cases htop:j=segs.length;subst htop;exact hAm62;have:=hA56 j (by omega);omega
    have hAk6:6<=segA Z0 segs k:=by
      cases k with
      | zero=>rw [segA_zero,phi_zeros hv.z0_z];simp [runZ] at hk2;omega
      | succ k'=>have:=hSuf56 (k'+1) (by omega) hkm;omega
    obtain ⟨hA_lo,hC_lo⟩:=downward_AC_bounds hL hdef hv hkm (by omega) hAk20 hlast
    set Zk:=runZ Z0 segs k
    have hZk_z:∀ z∈Zk,z=0:=by
      dsimp only [Zk]
      by_cases hk0:k=0
      · subst hk0;simpa [runZ] using hv.z0_z
      · rw [runZ_pos (by omega) (by omega)];exact (hv.segAt (r:=k - 1) (by omega)).2.2.2.2.2
    have hZk_5:Zk.length<=5:=by
      dsimp only [Zk]
      by_cases hk0:k=0
      · subst hk0;simpa [runZ] using hv.z0_5
      · rw [runZ_pos (by omega) (by omega)];exact (hv.segAt (r:=k - 1) (by omega)).2.2.2.2.1
    set Zk_left:=Zk.take (Zk.length - 2)
    have hZk_sp:Zk=Zk_left++[0,0]:=by
      have h1:=(List.take_append_drop (Zk.length - 2) Zk).symm
      have h2:(Zk.drop (Zk.length - 2)).length=2:=by simp;omega
      match hd:Zk.drop (Zk.length - 2) with
      | [a,b] =>
        have ha:=hZk_z a (List.mem_of_mem_drop (by rw [hd];exact List.mem_cons_self))
        have hb:=hZk_z b (List.mem_of_mem_drop (by rw [hd];exact List.mem_cons_of_mem _ List.mem_cons_self))
        subst ha;subst hb;rw [hd] at h1;exact h1
      | [] | [_] | _::_::_::_=>simp [hd] at h2
    have hpref_eq:flatSegs Z0 (segs.take k)=(Zk_left.reverse++bwRemDef Z0 segs k).reverse++[0,0]:=by
      have h1:=congrArg List.reverse (runZ_append_bwRemDef Z0 segs k (by omega))
      rw [List.reverse_reverse,List.reverse_append,List.reverse_reverse] at h1
      rw [←h1];dsimp only [Zk] at hZk_sp
      rw [hZk_sp,List.reverse_append,List.reverse_reverse,List.append_assoc]
    have hM_sp:wdef 8 L=(Zk_left.reverse++bwRemDef Z0 segs k).reverse++([0,0]++((segs.drop k).map (fun p=>p.1++p.2)).flatten):=by
      rw [hdef,← List.take_append_drop k segs,flatSegs_append,hpref_eq];simp [List.append_assoc]
    obtain ⟨L_pref,L_02fwd,hLsp1,hw_pref,hw_02fwd⟩:=list_map_split hM_sp
    obtain ⟨L_02,L_fwd,hLsp2,hw_02,hw_fwd⟩:=list_map_split hw_02fwd
    have h02len:L_02.length=2:=by have:=congrArg List.length hw_02;simp at this;exact this
    match L_02,h02len,hw_02,hLsp2 with
    | [P0,P1],_,hw_02,hLsp2 =>
      have hL_all:L=L_pref++[P0,P1]++L_fwd:=by rw [hLsp1,hLsp2];simp [List.append_assoc]
      have hne0:=hL.pieces_ne P0 (by rw [hL_all];simp)
      set e:=P0.head hne0
      have he:PermW 8 e:=hL.words P0 (by rw [hL_all];simp) e (List.head_mem hne0)
      set L':=relabChain e L
      have hL':IsWChain 8 L':=hL.relabel he
      set L_pref':=relabChain e L_pref
      set Q0:=P0.map (List.map (relab e))
      set Q1:=P1.map (List.map (relab e))
      set L_fwd':=relabChain e L_fwd
      have hL'_sp:L'=L_pref'++[Q0,Q1]++L_fwd':=by simp [L',L_pref',Q0,Q1,L_fwd',relabChain,hL_all]
      have hQ0ne:=hL'.pieces_ne Q0 (by rw [hL'_sp];simp)
      have hQ1ne:=hL'.pieces_ne Q1 (by rw [hL'_sp];simp)
      have hQ07:Q0.length=7:=by
        have h1:7 - P0.length=0:=(List.cons.inj hw_02).1
        have h2:=hL.size_le P0 (by rw [hL_all];simp);simp [Q0];omega
      have hQ17:Q1.length=7:=by
        have h1:7 - P1.length=0:=(List.cons.inj (List.cons.inj hw_02).2).1
        have h2:=hL.size_le P1 (by rw [hL_all];simp);simp [Q1];omega
      have hQ0hd:Q0.head hQ0ne=List.range' 1 8:=by
        simp only [Q0,List.head_map];rw [show P0.head hne0=e from rfl,map_relab_self he.1,he.2.1]
      have h02inf:IsWChain 8 [Q0,Q1]:=hL'.infix ⟨L_pref',L_fwd',by rw [hL'_sp]⟩
      have h02pw:List.Pairwise (fun a b=>¬ a ~r b) (Q0++Q1):=by simpa using h02inf.classes
      have hQ0eq:Q0=pieceWords (seam5W yInit02) 7:=by
        rw [root02_init_eqs.2.1,← hQ0hd,← hQ07]
        exact piece_eq_pieceWords Q0 hQ0ne (by omega) (h02inf.words Q0 (by simp)) (h02inf.doors Q0 (by simp)) (List.pairwise_append.mp h02pw).1
      have hQ1hd:Q1.head hQ1ne=seam5W (stepZ1W yInit02):=by
        rw [two_zeros_seam5 h02inf hQ07 hQ17]
        have hgl:=pieceWords_getLast (seam5W yInit02) 7 (by omega)
        have:Q0.getLast hQ0ne=pieceBlkW (seam5W yInit02) 6:=by simpa [←hQ0eq] using hgl
        rw [this];rfl
      have hQ1eq:Q1=pieceWords (seam5W (stepZ1W yInit02)) 7:=by
        rw [←hQ1hd,← hQ17]
        exact piece_eq_pieceWords Q1 hQ1ne (by omega) (h02inf.words Q1 (by simp)) (h02inf.doors Q1 (by simp)) (List.pairwise_append.mp h02pw).2.1
      have hzc02_eq:Q0++Q1=zeroChainWords yInit02 2:=by
        rw [hQ0eq,hQ1eq];simp [zeroChainWords,List.range_succ,stepZPowW]
      have hQ1gl:(Q1.getLast hQ1ne).rotate 7=stepZPowW 2 yInit02:=by
        have hgl:=pieceWords_getLast (seam5W (stepZ1W yInit02)) 7 (by omega)
        have:Q1.getLast hQ1ne=pieceBlkW (seam5W (stepZ1W yInit02)) 6:=by simpa [←hQ1eq] using hgl
        rw [this];rfl
      have hCfwd:IsWChain 8 (Q1::L_fwd'):=hL'.infix ⟨L_pref'++[Q0],[],by rw [hL'_sp];simp [List.append_assoc]⟩
      have hUfwd_disj:∀ w∈L_fwd'.flatten,∀ u∈zeroChainWords yInit02 2,¬ u ~r w:=by
        rw [←hzc02_eq]
        have hcls:=(hL'.infix (L':=[Q0,Q1]++L_fwd') ⟨L_pref',[],by rw [hL'_sp];simp [List.append_assoc]⟩).classes
        rw [List.flatten_append] at hcls
        have hpw:=List.pairwise_append.mp hcls
        exact fun w hw u hu=>hpw.2.2 u (by simpa using hu) w hw
      have hw_fwd':wdef 8 L_fwd'=((segs.drop k).map (fun p=>p.1++p.2)).flatten:=by
        rw [wdef_relabChain];exact hw_fwd
      have hdrop_ne:segs.drop k≠[]:=by intro h;have:=congrArg List.length h;simp at this;omega
      have hfc:FwdChain (stepZPowW 2 yInit02) (zeroChainWords yInit02 2) 28 0 0 2 0 L_fwd':=
        build_fwdChain_segs (segs.drop k) k Z0 segs Q1 L_fwd' (stepZPowW 2 yInit02) (zeroChainWords yInit02 2)
          28 2 0 k rfl hdrop_ne (le_refl _) hkm hv hCfwd hw_fwd' hQ1gl.symm hUfwd_disj (by omega)
          (fun _=>⟨rfl,rfl⟩) (fun h=>by omega) (by omega) hA_lo hlast hC_lo hA62 (by omega) (by omega) hAk20
      obtain ⟨hr48,hhr48_mem,hhr48_sc,hhr48_def,hhr48_cur,hhr48_hist⟩:=root02_hit (hzc02_eq▸h02pw) hfc
      have hsc48_val:(hr48.sc20:ℤ)=28+segA Z0 segs segs.length - segA Z0 segs k:=by
        rw [hhr48_sc,piecesEndSc_of_fwdChain (by omega) hfc,hw_fwd']
        have h1:flatSegs Z0 segs=flatSegs Z0 (segs.take k)++((segs.drop k).map (fun p=>p.1++p.2)).flatten:=by
          rw [←flatSegs_append,List.take_append_drop]
        have h2:=congrArg phi h1;rw [phi_append] at h2
        unfold segA;rw [List.take_length];omega
      have h62_48:62<=hr48.sc20:=by omega
      have hIn22:inHits22 hr48.y hr48.sc20 hr48.curLen hr48.curHist hr48.hist=true:=by
        have hall:=List.all_eq_true.mp hits48_ge62_in_hits22 hr48 hhr48_mem
        rw [N8Line1Local.cond_rec,Nat.ble_eq.mpr h62_48] at hall;exact hall
      obtain ⟨i,hi,hr,hget,_,hhr_sc_eq,_,hhr_cur_eq,hhr_hist_eq⟩:=inHits22_spec hIn22
      have hhr_sc:hr.sc20=piecesEndSc 28 L_fwd':=hhr_sc_eq.trans hhr48_sc
      have hhr_def:histDefSum hr.hist=piecesDefSum L_fwd':=hhr_hist_eq▸hhr48_def
      have hhr_cur:HistValid hr.curHist (zeroChainWords yInit02 2++L_fwd'.flatten):=hhr_cur_eq▸hhr48_cur
      have hhr_hist:HistValid hr.hist (zeroChainWords yInit02 2++L_fwd'.flatten):=hhr_hist_eq▸hhr48_hist
      set U_fwd:=zeroChainWords yInit02 2++L_fwd'.flatten
      have hU_fwd_P:∀ w∈U_fwd,PermW 8 w:=fun w hw=>by
        rcases List.mem_append.mp hw with h1 | h2
        · rw [←hzc02_eq] at h1;rcases List.mem_append.mp h1 with h | h
          · exact hL'.words Q0 (by rw [hL'_sp];simp) w h
          · exact hL'.words Q1 (by rw [hL'_sp];simp) w h
        · rcases List.mem_flatten.mp h2 with ⟨P,hP,hwP⟩
          exact hL'.words P (by rw [hL'_sp];simp [hP]) w hwP
      have ⟨_,_,_,_,hhr_dAcc_eq,_⟩:=hits22_revHist_valid hi hget hU_fwd_P hhr_cur hhr_hist
      have hsc_val:(hr.sc20:ℤ)=28+segA Z0 segs segs.length - segA Z0 segs k:=by
        rw [hhr_sc,piecesEndSc_of_fwdChain (by omega) hfc,hw_fwd']
        have h1:flatSegs Z0 segs=flatSegs Z0 (segs.take k)++((segs.drop k).map (fun p=>p.1++p.2)).flatten:=by
          rw [←flatSegs_append,List.take_append_drop]
        have h2:=congrArg phi h1;rw [phi_append] at h2
        unfold segA;rw [List.take_length];omega
      have hdAcc_val:hr.dAcc+(bwRemDef Z0 segs k).sum=(flatSegs Z0 segs).sum:=by
        rw [hhr_dAcc_eq,hhr_def,piecesDefSum_eq,hw_fwd',bwRemDef_sum Z0 segs hv k (by omega)]
        have h1:flatSegs Z0 segs=flatSegs Z0 (segs.take k)++((segs.drop k).map (fun p=>p.1++p.2)).flatten:=by
          rw [←flatSegs_append,List.take_append_drop]
        have h2:=congrArg List.sum h1;rw [List.sum_append] at h2;omega
      have hrevL':IsWChain 8 (revChain L'):=isWChain_revChain hL'
      have hrev_sp:revChain L'=revChain L_fwd'++[revPiece Q1,revPiece Q0]++revChain L_pref':=by
        rw [hL'_sp,revChain_append,revChain_append];simp [revChain,List.append_assoc]
      have hCbw0:IsWChain 8 (revPiece Q0::revChain L_pref'):=
        hrevL'.infix ⟨revChain L_fwd'++[revPiece Q1],[],by rw [hrev_sp];simp [List.append_assoc]⟩
      have hrevQ0_gl:((revPiece Q0).getLast (hCbw0.pieces_ne _ (by simp))).rotate 7=[8,7,6,5,4,3,2,1]:=by
        rw [revPiece_getLast hQ0ne,hQ0hd,revBlk_range8_rotate7.1]
      have hUbw_disj:∀ w∈(revChain L_pref').flatten,∀ u∈U_fwd.map revBlk,¬ u ~r w:=by
        have hcls0:=hrevL'.classes
        rw [hrev_sp,List.flatten_append] at hcls0
        have hcls:=List.pairwise_append.mp hcls0
        have hUeq:(revChain L_fwd'++[revPiece Q1,revPiece Q0]).flatten=(U_fwd.map revBlk).reverse:=by
          have:revChain L_fwd'++[revPiece Q1,revPiece Q0]=revChain ([Q0,Q1]++L_fwd'):=by
            rw [revChain_append];simp [revChain]
          rw [this,revChain_flatten];simp [U_fwd,← hzc02_eq,List.flatten_cons,List.append_assoc]
        rw [hUeq] at hcls
        exact fun w hw u hu=>hcls.2.2 u (List.mem_reverse.mpr hu) w hw
      have hw_revpref:wdef 8 (revChain L_pref')=Zk_left.reverse++bwRemDef Z0 segs k:=by
        change wdef 8 L_pref=_ at hw_pref
        rw [wdef_revChain,wdef_relabChain,hw_pref,List.reverse_reverse]
      obtain ⟨PsZkL,PsRem,hrev_pref_sp,hw_ZkL,hw_Rem⟩:=list_map_split hw_revpref
      change wdef 8 PsZkL=Zk_left.reverse at hw_ZkL;change wdef 8 PsRem=bwRemDef Z0 segs k at hw_Rem
      have hZkL_len:PsZkL.length=Zk_left.length:=by have:=congrArg List.length hw_ZkL;simpa [wdef] using this
      have hZkL_7:∀ P∈PsZkL,P.length=7:=fun P hP=>by
        have h0:7 - P.length∈Zk_left:=List.mem_reverse.mp (hw_ZkL▸List.mem_map.mpr ⟨P,hP,rfl⟩)
        have:=hZk_z _ (List.mem_of_mem_take h0)
        have:=hCbw0.size_le P (by rw [hrev_pref_sp];simp [hP]);omega
      have hZkL_eq_len:Zk_left.length=Zk.length - 2:=by simp [Zk_left]
      have hviol_bw:BwViol (Int.toNat (20+segA Z0 segs segs.length)) (flatSegs Z0 segs).sum:=by
        unfold BwViol;rw [segA_full]
        rcases hviol_phi with h | ⟨h1,h2⟩ | ⟨h1,h2⟩
        · exact Or.inl (by omega)
        · exact Or.inr (Or.inl ⟨h1,by omega⟩)
        · exact Or.inr (Or.inr ⟨h1,by omega⟩)
      have hbw:BwChain [8,7,6,5,4,3,2,1] (U_fwd.map revBlk) hr.sc20 hr.dAcc 0 2 0 (revChain L_pref'):=by
        rw [hrev_pref_sp] at hCbw0 hUbw_disj ⊢
        refine build_bw_zeroBlock PsZkL (revPiece Q0) PsRem [8,7,6,5,4,3,2,1] (U_fwd.map revBlk)
          hr.sc20 hr.dAcc 0 2 0 hCbw0 hrevQ0_gl.symm hUbw_disj hZkL_7
          (fun _=>by rw [revPiece_length,hQ07]) (by omega) (by rw [hZkL_len,hZkL_eq_len];omega)
          (by rw [hZkL_len,hZkL_eq_len];omega) (fun PZk hPZk_ne hPZk=>?_)
        have hif0:(if PsZkL=[] then 0 else 0)=0:=by split_ifs<;>rfl
        rw [hif0]
        have hCRem:IsWChain 8 (PZk::PsRem):=by
          cases PsZkL with
          | nil=>simp at hPZk;subst hPZk;simpa using hCbw0
          | cons P1' tl' =>
            have hne':P1'::tl'≠[]:=List.cons_ne_nil _ _
            have hsp':P1'::tl'=(P1'::tl').dropLast++[PZk]:=by
              rw [hPZk,List.getLast_cons hne'];exact (List.dropLast_append_getLast hne').symm
            exact hCbw0.infix ⟨revPiece Q0::(P1'::tl').dropLast,[],by rw [hsp'];simp [List.append_assoc]⟩
        have hURem:∀ w∈PsRem.flatten,∀ u∈U_fwd.map revBlk++PsZkL.flatten,¬ u ~r w:=by
          intro w hw u hu
          rcases List.mem_append.mp hu with h1 | h2
          · exact hUbw_disj w (by simp [hw]) u h1
          · have hcls:=List.pairwise_append.mp (by simpa [List.flatten_cons,List.flatten_append] using
              (List.pairwise_append.mp (by simpa [List.flatten_cons] using hCbw0.classes)).2.1)
            exact hcls.2.2 u h2 w hw
        exact build_bwChain_segs k Z0 segs PZk PsRem ((PZk.getLast hPZk_ne).rotate 7)
          (U_fwd.map revBlk++PsZkL.flatten) (hr.sc20+4*PsZkL.length) hr.dAcc (2+PsZkL.length) 0
          hkm hv hCRem hw_Rem rfl hURem (fun h=>by omega)
          (by rw [Nat.cast_add,Nat.cast_mul,hZkL_len,hZkL_eq_len,hsc_val];change _=_+4*(Zk.length:ℤ);omega)
          hdAcc_val hA56 hSuf56 hAm54 hAm62 hviol_bw
      exact hits22_bw_contra hi hget hU_fwd_P hhr_cur hhr_hist (fun _ h=>List.mem_append_left _ h)
        zeroChainWords_yInitBw2_pw hbw
    | [],h,_,_ | [_],h,_,_ | _::_::_::_,h,_,_=>simp at h
/-- Main unconditional pure-kernel Line 1+Tight-Zone theorem for `n=8`. -/
theorem n8_line1_zone_sound
    (L : List (List (Hunter.Vtx 8))) (R W R' : List ℕ)
    (hL : SuperpermLowerBounds.IsModelChain 8 L)
    (hsub : ∃ pre post, SuperpermLowerBounds.modelDeficits 8 L = pre ++ (R ++ W ++ R') ++ post)
    (hR1 : 1 ≤ R.length) (hR5 : R.length ≤ 5)
    (hR'1 : 1 ≤ R'.length) (hR'5 : R'.length ≤ 5)
    (hzR : ∀ z ∈ R, z = 0) (hzR' : ∀ z ∈ R', z = 0)
    (hU : SuperpermLowerBounds.ChainC.UnitRule (R ++ W ++ R'))
    (hrunR : ∀ pre' y Z post', SuperpermLowerBounds.modelDeficits 8 L = pre' ++ y :: Z ++ post' →
      (∀ z ∈ Z, z = 0) → 0 < y → Z.length ≤ 5)
    (hW : SuperpermLowerBounds.ChainC.IsWindow W) :
    let M := R ++ W ++ R'
    4 * M.length ≤ 9 * M.sum + 56 ∧
    (105 ≤ M.sum → 4 * M.length ≤ 9 * M.sum + 54) ∧
    (111 ≤ M.sum → 4 * M.length ≤ 9 * M.sum + 53) := by
  have hLw:IsWChain 8 (L.map (List.map Subtype.val)):=isWChain_of_modelChain hL
  rcases hsub with ⟨pre,post,hdef_all⟩
  have hdef_w:wdef 8 (L.map (List.map Subtype.val))=pre++((R++W++R')++post):=by
    rw [←modelDeficits_eq,hdef_all,List.append_assoc]
  obtain ⟨Lpre,Lmp,hL1,_,hmp⟩:=list_map_split hdef_w
  obtain ⟨LM,Lpost,hL2,hwM,_⟩:=list_map_split hmp
  have hLM:IsWChain 8 LM:=hLw.infix ⟨Lpre,Lpost,by rw [hL1,hL2];simp [List.append_assoc]⟩
  have h6:∀ x∈R++W++R',x ≤ 6:=fun x hx=>by
    rw [←hwM] at hx;rcases List.mem_map.mp hx with ⟨P,hP,rfl⟩
    have:=List.length_pos_of_ne_nil (hLM.pieces_ne P hP);omega
  have hZ5:∀ a Z b,R++W++R'=a++Z++b->(∀ z∈Z,z=0)->Z.length ≤ 5:=by
    intro a Z b heq hzZ
    obtain ⟨M0,Z0',ha_eq,hZ0',hM0⟩:=ChainC.split_back (fun x=>x=0) a
    rcases hM0 with rfl | ⟨t,y,rfl,hy⟩
    · rw [List.nil_append] at ha_eq;subst Z0'
      rcases hW.first_partial with ⟨x0,Wtl,hW_eq,hx0⟩
      by_contra hgt
      have hlen:R.length<(a++Z).length:=by simp;omega
      have hmem_x0:(R++(x0::Wtl)++R')[R.length]'(by simp)=x0:=by
        simp [List.append_assoc]
      have heq':R++(x0::Wtl)++R'=(a++Z)++b:=by rw [←hW_eq,heq]
      have hmem_0:((a++Z)++b)[R.length]'(by rw [←heq'];simp)=0:=by
        rw [List.getElem_append_left hlen]
        have hm:=List.getElem_mem (l:=a++Z) hlen
        rcases List.mem_append.mp hm with h1 | h2;exact hZ0' _ h1;exact hzZ _ h2
      have hEq2:(R++(x0::Wtl)++R')[R.length]'(by simp) =
          ((a++Z)++b)[R.length]'(by rw [←heq'];simp):=by congr 1
      omega
    · have h1:=hrunR (pre++t) y (Z0'++Z) (b++post)
        (by rw [hdef_all,heq,ha_eq];simp [List.append_assoc])
        (fun z hz=>by rcases List.mem_append.mp hz with h1 | h2;exact hZ0' z h1;exact hzZ z h2)
        (by omega)
      simp at h1;omega
  obtain ⟨segs,hflat,hv⟩:=decompose_sandwiched W.length R W R' (le_refl _) hR1 hR5 hzR hR'1 hR'5 hzR' hW hU h6 hZ5
  have hres:=n8_wchain_line1_zone (flatSegs R segs).length LM R segs (le_refl _) hLM (hwM.trans hflat.symm) hv
  rw [hflat] at hres
  dsimp only [phi] at hres
  exact ⟨by omega,fun h=>by have:=hres.2.1 h;omega,fun h=>by have:=hres.2.2 h;omega⟩

theorem hits48All_dAcc_ok :
    hits48All.all (fun h => Nat.beq (Nat.shiftRight h.hist 5120) 0 && Nat.beq (histDefSumF 80 h.hist) h.dAcc) = true := by
  decide +kernel

theorem hit48_histDefSum_eq {hr : Hit48Rec} (hmem : hr ∈ hits48All) :
    histDefSum hr.hist = hr.dAcc := by
  have h := List.all_eq_true.mp hits48All_dAcc_ok hr hmem
  simp only [Bool.and_eq_true] at h
  have hshr0 : hr.hist / 2 ^ 5120 = 0 := by
    have := Nat.eq_of_beq_eq_true h.1
    rwa [shiftRight_eq_div0] at this
  have hlt : hr.hist < 2 ^ (80 * 64) := by
    by_contra hge
    have h1 : 1 ≤ hr.hist / 2 ^ 5120 := (Nat.le_div_iff_mul_le (Nat.pow_pos (by omega))).mpr (by omega)
    omega
  rw [histDefSum_eq_fuel 80 hr.hist hlt, ← histDefSumF_eq]
  exact Nat.eq_of_beq_eq_true h.2

/-- Forward `sc20 >= 56` (`Phi >= 48`) hit extraction for any sandwiched `IsWChain 8`. -/
theorem n8_wchain_fwd48_hit
    {L : List (List (List ℕ))} {Z0 : List ℕ} {segs : List (List ℕ × List ℕ)}
    (hL : IsWChain 8 L) (hdef : wdef 8 L = flatSegs Z0 segs) (hv : ValidSegs Z0 segs)
    (h48 : 48 ≤ phi (flatSegs Z0 segs)) :
    ∃ (k : ℕ) (e : List ℕ) (L_pref : List (List (List ℕ))) (P0 P1 : List (List ℕ))
      (L_fwd : List (List (List ℕ))) (hr : Hit48Rec),
      k < segs.length ∧ PermW 8 e ∧ L = L_pref ++ [P0, P1] ++ L_fwd ∧
      P0.length = 7 ∧ P1.length = 7 ∧
      (∀ hne : P0 ≠ [], P0.head hne = e) ∧
      hr ∈ hits48All ∧
      (hr.sc20 : ℤ) = 28 + segA Z0 segs segs.length - segA Z0 segs k ∧
      segA Z0 segs k ≤ 20 ∧
      hr.dAcc = (wdef 8 L_fwd).sum ∧
      HistValid hr.curHist (([P0, P1] ++ L_fwd).flatten.map (List.map (relab e))) ∧
      HistValid hr.hist (([P0, P1] ++ L_fwd).flatten.map (List.map (relab e))) ∧
      2 ≤ (runZ Z0 segs k).length ∧
      wdef 8 (revChain L_pref) = ((runZ Z0 segs k).take ((runZ Z0 segs k).length - 2)).reverse ++ bwRemDef Z0 segs k ∧
      (∀ j ≤ segs.length, segA Z0 segs j ≤ 56) ∧
      (∀ j ≤ segs.length, 111 ≤ (flatSegs Z0 (segs.take j)).sum → segA Z0 segs j ≤ 53) := by
  have hAm48 : 48 ≤ segA Z0 segs segs.length := by rw [segA_full]; exact h48
  obtain ⟨hm2, k, hkm, hk2, hAk20, hlast⟩ := exists_last_min hv hAm48
  have hPrefAll : ∀ j ≤ segs.length,
      segA Z0 segs j ≤ 56 ∧ (111 ≤ (flatSegs Z0 (segs.take j)).sum → segA Z0 segs j ≤ 53) := by
    intro j hj
    cases j with
    | zero =>
      rw [segA_zero, phi_zeros hv.z0_z]
      have hzsum : (flatSegs Z0 (segs.take 0)).sum = 0 := by
        simpa [flatSegs] using ChainC.sum_eq_zero_of_zeros Z0 hv.z0_z
      have := hv.z0_5; omega
    | succ j' =>
      have hflat_eq : flatSegs Z0 segs = flatSegs Z0 (segs.take (j' + 1)) ++
          ((segs.drop (j' + 1)).map (fun p => p.1 ++ p.2)).flatten := by
        rw [← flatSegs_append, List.take_append_drop]
      obtain ⟨L1, L2, hLsp, hw1, _⟩ := list_map_split (hdef.trans hflat_eq)
      have hres := n8_wchain_line1_zone (flatSegs Z0 (segs.take (j' + 1))).length L1 Z0 (segs.take (j' + 1))
        (le_refl _) (hL.infix ⟨[], L2, by simp [hLsp]⟩) hw1 (validSegs_take hv (by omega) hj)
      exact ⟨hres.1, hres.2.2⟩
  have hA62 : ∀ j ≤ segs.length, segA Z0 segs j ≤ 62 := fun j hj => by have := (hPrefAll j hj).1; omega
  have hSuf56 : ∀ j, 1 ≤ j → j < segs.length →
      segA Z0 segs segs.length - segA Z0 segs j + 4 * ((runZ Z0 segs j).length : ℤ) ≤ 56 := fun j hj1 hjm => by
    have hsp := segs_split_at segs hj1 (by omega)
    have hflat_eq : flatSegs Z0 segs = (flatSegs Z0 (segs.take (j - 1)) ++ (segs[j - 1]'(by omega)).1) ++
        flatSegs (segs[j - 1]'(by omega)).2 (segs.drop j) := by
      conv_lhs => rw [hsp]
      rw [flatSegs_append, flatSegs_append]; simp [flatSegs, List.append_assoc]
    obtain ⟨L1, L2, hLsp, _, hw2⟩ := list_map_split (hdef.trans hflat_eq)
    have hres := (n8_wchain_line1_zone _ L2 _ (segs.drop j) (le_refl _)
      (hL.infix ⟨L1, [], by simp [hLsp]⟩) hw2 (validSegs_drop hv hj1 hjm)).1
    rw [segA_suffix (Z0 := Z0) hj1 hjm] at hres
    have hrun_eq : runZ Z0 segs j = (segs[j - 1]'(by omega)).2 := runZ_pos hj1 (by omega)
    have hs := hv.segAt (r := j - 1) (by omega)
    rw [phi_zeros hs.2.2.2.2.2] at hres; rw [hrun_eq]; exact hres
  have hAk0 : 0 ≤ segA Z0 segs k := by
    cases k with
    | zero => rw [segA_zero, phi_zeros hv.z0_z]; simp [runZ] at hk2; omega
    | succ k' => have := hSuf56 (k' + 1) (by omega) hkm; omega
  obtain ⟨hA_lo, hC_lo⟩ := downward_AC_bounds hL hdef hv hkm hAm48 hAk20 hlast
  set Zk := runZ Z0 segs k
  have hZk_z : ∀ z ∈ Zk, z = 0 := by
    dsimp only [Zk]
    by_cases hk0 : k = 0
    · subst hk0; simpa [runZ] using hv.z0_z
    · rw [runZ_pos (by omega) (by omega)]; exact (hv.segAt (r := k - 1) (by omega)).2.2.2.2.2
  set Zk_left := Zk.take (Zk.length - 2)
  have hZk_sp : Zk = Zk_left ++ [0, 0] := by
    have h1 := (List.take_append_drop (Zk.length - 2) Zk).symm
    have h2 : (Zk.drop (Zk.length - 2)).length = 2 := by simp; omega
    match hd : Zk.drop (Zk.length - 2) with
    | [a, b] =>
      have ha := hZk_z a (List.mem_of_mem_drop (by rw [hd]; exact List.mem_cons_self))
      have hb := hZk_z b (List.mem_of_mem_drop (by rw [hd]; exact List.mem_cons_of_mem _ List.mem_cons_self))
      subst ha; subst hb; rw [hd] at h1; exact h1
    | [] | [_] | _ :: _ :: _ :: _ => simp [hd] at h2
  have hpref_eq : flatSegs Z0 (segs.take k) = (Zk_left.reverse ++ bwRemDef Z0 segs k).reverse ++ [0, 0] := by
    have h1 := congrArg List.reverse (runZ_append_bwRemDef Z0 segs k (by omega))
    rw [List.reverse_reverse, List.reverse_append, List.reverse_reverse] at h1
    rw [← h1]; dsimp only [Zk] at hZk_sp
    rw [hZk_sp, List.reverse_append, List.reverse_reverse, List.append_assoc]
  have hM_sp : wdef 8 L = (Zk_left.reverse ++ bwRemDef Z0 segs k).reverse ++
      ([0, 0] ++ ((segs.drop k).map (fun p => p.1 ++ p.2)).flatten) := by
    rw [hdef, ← List.take_append_drop k segs, flatSegs_append, hpref_eq]; simp [List.append_assoc]
  obtain ⟨L_pref, L_02fwd, hLsp1, hw_pref, hw_02fwd⟩ := list_map_split hM_sp
  obtain ⟨L_02, L_fwd, hLsp2, hw_02, hw_fwd⟩ := list_map_split hw_02fwd
  have h02len : L_02.length = 2 := by have := congrArg List.length hw_02; simp at this; exact this
  match L_02, h02len, hw_02, hLsp2 with
  | [P0, P1], _, hw_02, hLsp2 =>
    have hL_all : L = L_pref ++ [P0, P1] ++ L_fwd := by rw [hLsp1, hLsp2]; simp [List.append_assoc]
    have hne0 := hL.pieces_ne P0 (by rw [hL_all]; simp)
    set e := P0.head hne0
    have he : PermW 8 e := hL.words P0 (by rw [hL_all]; simp) e (List.head_mem hne0)
    set L' := relabChain e L
    have hL' : IsWChain 8 L' := hL.relabel he
    set L_pref' := relabChain e L_pref
    set Q0 := P0.map (List.map (relab e))
    set Q1 := P1.map (List.map (relab e))
    set L_fwd' := relabChain e L_fwd
    have hL'_sp : L' = L_pref' ++ [Q0, Q1] ++ L_fwd' := by simp [L', L_pref', Q0, Q1, L_fwd', relabChain, hL_all]
    have hQ0ne := hL'.pieces_ne Q0 (by rw [hL'_sp]; simp)
    have hQ1ne := hL'.pieces_ne Q1 (by rw [hL'_sp]; simp)
    have hP07 : P0.length = 7 := by
      have h1 : 7 - P0.length = 0 := (List.cons.inj hw_02).1
      have h2 := hL.size_le P0 (by rw [hL_all]; simp); omega
    have hP17 : P1.length = 7 := by
      have h1 : 7 - P1.length = 0 := (List.cons.inj (List.cons.inj hw_02).2).1
      have h2 := hL.size_le P1 (by rw [hL_all]; simp); omega
    have hQ07 : Q0.length = 7 := by simp [Q0, hP07]
    have hQ17 : Q1.length = 7 := by simp [Q1, hP17]
    have hQ0hd : Q0.head hQ0ne = List.range' 1 8 := by
      simp only [Q0, List.head_map]; rw [show P0.head hne0 = e from rfl, map_relab_self he.1, he.2.1]
    have h02inf : IsWChain 8 [Q0, Q1] := hL'.infix ⟨L_pref', L_fwd', by rw [hL'_sp]⟩
    have h02pw : List.Pairwise (fun a b => ¬ a ~r b) (Q0 ++ Q1) := by simpa using h02inf.classes
    have hQ0eq : Q0 = pieceWords (seam5W yInit02) 7 := by
      rw [root02_init_eqs.2.1, ← hQ0hd, ← hQ07]
      exact piece_eq_pieceWords Q0 hQ0ne (by omega) (h02inf.words Q0 (by simp)) (h02inf.doors Q0 (by simp))
        (List.pairwise_append.mp h02pw).1
    have hQ1hd : Q1.head hQ1ne = seam5W (stepZ1W yInit02) := by
      rw [two_zeros_seam5 h02inf hQ07 hQ17]
      have hgl := pieceWords_getLast (seam5W yInit02) 7 (by omega)
      have : Q0.getLast hQ0ne = pieceBlkW (seam5W yInit02) 6 := by simpa [← hQ0eq] using hgl
      rw [this]; rfl
    have hQ1eq : Q1 = pieceWords (seam5W (stepZ1W yInit02)) 7 := by
      rw [← hQ1hd, ← hQ17]
      exact piece_eq_pieceWords Q1 hQ1ne (by omega) (h02inf.words Q1 (by simp)) (h02inf.doors Q1 (by simp))
        (List.pairwise_append.mp h02pw).2.1
    have hzc02_eq : Q0 ++ Q1 = zeroChainWords yInit02 2 := by
      rw [hQ0eq, hQ1eq]; simp [zeroChainWords, List.range_succ, stepZPowW]
    have hQ1gl : (Q1.getLast hQ1ne).rotate 7 = stepZPowW 2 yInit02 := by
      have hgl := pieceWords_getLast (seam5W (stepZ1W yInit02)) 7 (by omega)
      have : Q1.getLast hQ1ne = pieceBlkW (seam5W (stepZ1W yInit02)) 6 := by simpa [← hQ1eq] using hgl
      rw [this]; rfl
    have hCfwd : IsWChain 8 (Q1 :: L_fwd') := hL'.infix ⟨L_pref' ++ [Q0], [], by rw [hL'_sp]; simp [List.append_assoc]⟩
    have hUfwd_disj : ∀ w ∈ L_fwd'.flatten, ∀ u ∈ zeroChainWords yInit02 2, ¬ u ~r w := by
      rw [← hzc02_eq]
      have hcls := (hL'.infix (L' := [Q0, Q1] ++ L_fwd') ⟨L_pref', [], by rw [hL'_sp]; simp [List.append_assoc]⟩).classes
      rw [List.flatten_append] at hcls
      have hpw := List.pairwise_append.mp hcls
      exact fun w hw u hu => hpw.2.2 u (by simpa using hu) w hw
    have hw_fwd' : wdef 8 L_fwd' = ((segs.drop k).map (fun p => p.1 ++ p.2)).flatten := by
      rw [wdef_relabChain]; exact hw_fwd
    have hdrop_ne : segs.drop k ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
    have hfc : FwdChain (stepZPowW 2 yInit02) (zeroChainWords yInit02 2) 28 0 0 2 0 L_fwd' :=
      build_fwdChain_segs (segs.drop k) k Z0 segs Q1 L_fwd' (stepZPowW 2 yInit02) (zeroChainWords yInit02 2)
        28 2 0 k rfl hdrop_ne (le_refl _) hkm hv hCfwd hw_fwd' hQ1gl.symm hUfwd_disj (by omega)
        (fun _ => ⟨rfl, rfl⟩) (fun h => by omega) (by omega) hA_lo hlast hC_lo hA62 hAk0 hAm48 hAk20
    obtain ⟨hr, hhr_mem, hhr_sc, hhr_def, hhr_cur, hhr_hist⟩ := root02_hit (hzc02_eq ▸ h02pw) hfc
    have hsc_val : (hr.sc20 : ℤ) = 28 + segA Z0 segs segs.length - segA Z0 segs k := by
      rw [hhr_sc, piecesEndSc_of_fwdChain (by omega) hfc, hw_fwd']
      have h1 : flatSegs Z0 segs = flatSegs Z0 (segs.take k) ++ ((segs.drop k).map (fun p => p.1 ++ p.2)).flatten := by
        rw [← flatSegs_append, List.take_append_drop]
      have h2 := congrArg phi h1; rw [phi_append] at h2
      unfold segA; rw [List.take_length]; omega
    have hdAcc_eq : hr.dAcc = (wdef 8 L_fwd).sum := by
      rw [← hit48_histDefSum_eq hhr_mem, hhr_def, piecesDefSum_eq, wdef_relabChain]
    have hUeq : zeroChainWords yInit02 2 ++ L_fwd'.flatten = ([P0, P1] ++ L_fwd).flatten.map (List.map (relab e)) := by
      rw [← hzc02_eq]
      simp only [Q0, Q1, L_fwd', relabChain, List.flatten_append, List.flatten_cons, List.flatten_nil,
        List.append_nil, List.map_append, List.map_flatten]
    have hrev_pref_w : wdef 8 (revChain L_pref) = Zk_left.reverse ++ bwRemDef Z0 segs k := by
      change wdef 8 L_pref = _ at hw_pref
      rw [wdef_revChain, hw_pref, List.reverse_reverse]
    exact ⟨k, e, L_pref, P0, P1, L_fwd, hr, hkm, he, hL_all, hP07, hP17, fun _ => rfl, hhr_mem,
      hsc_val, hAk20, hdAcc_eq, hUeq ▸ hhr_cur, hUeq ▸ hhr_hist, hk2, hrev_pref_w,
      fun j hj => (hPrefAll j hj).1, fun j hj => (hPrefAll j hj).2⟩
  | [], h, _, _ | [_], h, _, _ | _ :: _ :: _ :: _, h, _, _ => simp at h
end Superperm.SmallN.N8Line1Sound

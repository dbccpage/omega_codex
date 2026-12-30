import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.FrameLimits
import Gln.GaussianModel.SteinbergForms.FilledFibre.Ultralimit.CopiesLength

noncomputable section
namespace SteinbergForms.Filling
open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Limit Stage
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep IsProj Small)
open Divisor (deg volume)
variable [SteinbergRankThree.Datum] {n : ℕ} {K : Lin} [Tensor K] [ValuedField K] {I : Type} {𝒰 : Ultrafilter I} {X Λ : Type} (V : ValuedPow 𝒰 1 K) [IsScaled V]

namespace Limit

variable (K 𝒰) in
def null : AddSubgroup (I → Bop K) where
  carrier := {u | ∀ t, ∀ δ > 0, ∀ᶠ i in 𝒰, Small t δ (u i)}
  zero_mem' _ _ p := .of_forall fun _ => Deep.zero.small p.le
  neg_mem' h t δ p := (h t δ p).mono fun _ => .neg
  add_mem' h k t δ p := by filter_upwards [h t _ (half_pos p), k t _ (half_pos p)] with i h k using add_halves δ ▸ h.add k

theorem limitBoundedOperator_of_null {u : I → Bop K} (h : u ∈ null K 𝒰) : limitBoundedOperator V u = 0 := by
  by_cases l : Limited 𝒰 u
  swap; · exact limitBoundedOperator_of_not V l
  refine (limitBoundedOperator_eq_zero_iff V l).2 fun t => (tendsto_zero_iff_le fun _ => len_nonneg ..).2 fun ε e => ?_
  obtain ⟨s, l⟩ := l.exists_le
  obtain ⟨δ, d, e⟩ := exists_pos_mul_lt e |t - s|
  filter_upwards [l, h t δ d] with i l h using (len_le_abs h l).trans e.le

theorem exists_sites {α : Type} [Countable α] {a : α → I → Bop K} (h : ∀ j, Limited 𝒰 (a j)) : ∀ᶠ S in Site.large, ∀ j i, (a j i).On S := by
  choose S s o using fun j => (h j).sites
  exact (Site.eventually_subset (Set.countable_iUnion s)).mono fun _ l j i => (o j i).mono ((Set.subset_iUnion S j).trans l)

end Limit

structure RegularFormGerms.Clear (Z : RegularFormGerms n K 𝒰 X Λ) (W : Finset (Wall n)) (F : Divisor n) (a : I → X → Bop K) : Prop where
  mem : Z.Fine a
  clear : Z.clear W a
  acts (D E) : D.support ⊆ W → E - D = F → ∃ A, Limited 𝒰 A ∧ Z.Acts (Z.pts W) a (fun _ => D) (fun _ => E) 1 A

theorem RegularFormGerms.eventually_clear (Z : RegularFormGerms n K 𝒰 X Λ) {F a} (h : a ∈ Z.regular F) : ∀ᶠ W in atTop, Z.Clear W F a := by
  filter_upwards [Z.clear_of_mem h, Z.acts h] with _ using .mk (Z.fine h)

namespace Stages
variable (Z : Stages n K 𝒰 X Λ) {v : Λ} {D E : Divisor n} {u w : I → Bop K}

theorem magnus_carries_limitOperator {W a A} (h : Z.Acts (Z.pts W) a (fun _ => D) (fun _ => E) 1 A) (f : Z.Fine a) (l : Limited 𝒰 A) :
    (Z.toJets V).Carries (Z.value V · a) D E ((Z.frame D).magnusAuxiliaryRingMap V (Z.frame E) A) :=
  ⟨Blow.one_comp V _ _ l, fun v F => (Z.jet_comp V v _ l E F).trans (by rw [Z.magnus_limitOperator_jets_read_mul V v _ h f (.const 1) l, mul_one]; rfl)⟩

theorem acts_of_null (h : ∀ t, Tendsto (fun i => Z.copies i * (u i - w i).len t) 𝒰 (𝓝 0)) : Z.Acts (Z.pts D.support) 1 (fun _ => D) (fun _ => D) u w := by
  have := Z.unbounded
  obtain ⟨⟨τ, T, h⟩, N, m, b⟩ := And.intro (exists_trim h) (Z.rel_bounded D)
  refine ⟨N, m, τ, T, fun x m t ε p => ?_⟩
  obtain ⟨s, b⟩ := b x m
  filter_upwards [b, h (t - s)] with i b h
  exact .of_rel (by simpa [sub_mul] using (Z.isRel ..).add ((Z.isRel ..).right b h (add_sub_cancel s t).ge) (Z.rel_refl _ _ _ _ (w i * τ i))) p.le

theorem acts_of_proj (x : Limited 𝒰 u) (y : Limited 𝒰 w) (h : ∀ t, Tendsto (fun i => Z.copies i * (Z.proj D i * (u i - w i)).len t) 𝒰 (𝓝 0)) :
    Z.Acts (Z.pts D.support) 1 (fun _ => D) (fun _ => D) u w := by
  simpa only [one_mul] using (((Z.acts_proj D).right x).trans (Z.acts_of_null (w := Z.proj D * w) (by simpa [mul_sub] using h))).trans
    ((Z.acts_proj D).right y).symm

theorem eq_of_jet {ι : Type} [Finite ι] {A B : V.K.Map ι (Fin (Z.dim D))} (h : (Z.jet V v D D).comp A = (Z.jet V v D D).comp B) :
    (Z.one V D).comp A = (Z.one V D).comp B := Lin.Map.ext fun u => sub_eq_zero.1 <| by
  rw [Lin.Map.comp_apply, Lin.Map.comp_apply, ← map_sub]
  exact (Z.toJets V).eq_zero_of_jet v congr($((Z.toJets V).proj_proj D) _) (congr($((Z.toJets V).jet_proj v D D) _).trans
    ((map_sub ..).trans (sub_eq_zero.2 congr($h u))))

theorem basis_comp_jet (v D) : (Z.basis V v D).comp (Z.jet V v D D) = Z.one V D := by
  refine .trans ?_ (Z.eq_of_jet V (v := v) (A := (Z.basis V v D).comp (Z.jet V v D D)) (B := 1) ?_) <;> rw [← Lin.Map.comp_assoc]
  · rw [Blow.one_comp V _ _ (Z.limited_lift v D)]
  · rw [jet_basis_self]; exact Blow.one_comp V _ _ (Z.limited_read ..)

theorem basis_jet {ι : Type} [Finite ι] {A : V.K.Map ι (Fin (Z.dim D))} (h : A.act (ball 0) ≤ Z.lattice V v D) :
    (Z.basis V v D).comp ((Z.jet V v D D).comp A) = A := by
  obtain ⟨B, rfl⟩ := SteinbergRankThree.Lam.exists_comp_of_range_le (f := A) (g := Z.basis V v D) (by simpa [lattice] using span.mono h)
  simp only [← Lin.Map.comp_assoc, basis_comp_jet, Blow.one_comp V _ _ (Z.limited_lift v D)]

variable {Z} {J A ι : Type} [Fintype J] [Finite A] [Finite ι] {D : J ⊕ A → Divisor n} (E : J ⊕ A → Divisor n) {θ : J ⊕ A → ℝ}
  {B : ∀ j, V.K.Map ι (Fin (Z.dim (D j)))} {c : A → J → I → X → Bop K} {ε : ℝ} {S : Set Site} {W : Finset (Wall n)} (e : 0 < ε) (p : ∀ j, 0 < θ j)
  (cS : S.Countable) (hD : ∀ j, (D j).support ⊆ W) (hE : ∀ j, (E j).support ⊆ W) (hB : ∀ j, (B j).act (ball 0) ≤ Z.lattice V v (D j))
  (hc : ∀ a j, Z.Clear W (D (.inr a) - D (.inl j)) (c a j))
  (rel : ∀ a F, (Z.jet V v _ F).comp (B (.inr a)) = ∑ j, (rep _ (Z.value V v (c a j))).comp ((Z.jet V v _ F).comp (B (.inl j))))
include e p cS hD hE hB hc rel

theorem strong {w φ P Good} (make : Z.Makes v w φ W P Good) :
    ∃ s : J ⊕ A → I → X → Bop K, (∀ a, ∀ x ∈ P, (fun i => ∑ j, c a j i (φ i (x i)) * s (.inl j) i (x i) - s (.inr a) i (x i)) ∈ null K 𝒰) ∧
      ∀ j, (∀ᶠ i in 𝒰, len ((Z.jet V v _ (D j)).act ((B j).act (ball 0))) (ball (θ j - Z.height v (D j))) ≤
          Z.unit * volume (D j) * (Z.mass w i fun l => (s j i (Z.pt w i l)).len (θ j - Z.height v (D j))) + ε) ∧
        ∃ Q u, Good (D j) (E j) (θ j) (ε / 2) (S ∪ Q) u (s j) ∧ ∀ {N} (r : Fin N → I → X → Bop K) (F t), (∀ l, Z.Fine (r l)) → (∀ l i, Off Q (r l i)) →
          Tendsto (fun i => Z.copies i * len (Finset.univ.sup fun l => (mix (Z.block v F i) (r l i ∘ Z.pt v i) * (Z.read v (D j) F i * u i)).lattice) (ball t))
            𝒰 (𝓝 (len (Finset.univ.sup fun l => (rep _ (Z.value V v (r l))).act ((Z.jet V v _ F).act ((B j).act (ball 0)))) (ball t))) := by
  classical
  have := Fintype.ofFinite A
  choose M lM hM using fun a j => (hc a j).acts _ _ (hD (.inl j)) rfl
  have L (j) := Z.limited_lift v (D j)
  obtain ⟨R, cR, sR, oM, oL⟩ := Site.exists_large ((Site.eventually_subset Z.countable).and ((exists_sites fun j : A × J => lM j.1 j.2).and (exists_sites L)))
  have I (j) := (act_mono _ (hB j)).trans ((Z.toJets V).jet_le v (D j) (D j))
  obtain ⟨y, Q, cQ, dQ, hy, H⟩ := exists_unfold V (fun j => Z.jets v (D j)) (fun j => (Z.jet V v _ _).comp (B j))
    (fun j => by rw [act_comp]; exact within_ball (I j) 0) Z.tendsto_copies cR sR
  have H₁ {d e} (β : Blow 𝒰 Z.copies Z.sites d e) (j) {N} (x : Fin N → _) (h : ∀ l, Limited 𝒰 (x l) ∧ ∀ i, (x l i).On Qᶜ) (t) :
      Tendsto (fun i => Z.copies i * len (Finset.univ.sup fun l => (e i * (x l i * y j i)).lattice) (ball t)) 𝒰
        (𝓝 (len (Finset.univ.sup fun l => (((Z.jets v _).magnusAuxiliaryRingMap V β (x l)).comp ((Z.jet V v _ (D j)).comp (B j))).act (ball 0)) (ball t))) := by
    convert H β .univ (fun l k => if k = j then x l else 0) (fun l k => by split; exacts [h l, ⟨.const 0, by simp⟩]) t using 7 with l
    · simp [ite_apply]
    · rw [Fintype.sum_eq_single j fun k n => by rw [ite_eq_right n, Blow.magnus_limitOperator_eq_zero_of_tendsto V _ _ (x := 0) (.const 0) (by simp [Deep.zero.len])]; rfl]; simp
  have G (j F) : ((Z.jets v _).magnusAuxiliaryRingMap V (Z.jets v F) (Z.read v (D j) F * Z.lift v (D j))).comp ((Z.jet V v _ (D j)).comp (B j)) = (Z.jet V v _ F).comp (B j) := by
    rw [← jet_basis, Lin.Map.comp_assoc, Z.basis_jet V (hB j)]
  have O (j F) : Limited 𝒰 (Z.read v (D j) F * Z.lift v (D j)) ∧ ∀ i, (Z.read v (D j) F i * Z.lift v (D j) i).On Qᶜ :=
    ⟨(Z.limited_read ..).mul (L j), fun i => (((Z.on_read ..).mono (Z.core_subset.trans sR)).mul (oL j i)).mono dQ⟩
  let u (j) := Z.lift v (D j) * y j
  have U (j) : Limited 𝒰 (u j) := (L j).mul (hy j).1
  have U' (a) : Limited 𝒰 (∑ j, M a j * u (.inl j)) := by rw [Finset.sum_fn]; exact .sum _ fun j _ => (lM a j).mul (U _)
  have sum (a) := Z.acts_of_proj (D := D (.inr a)) (U' a) (U (.inr a)) fun t => by
    let x : J ⊕ A → _ := Sum.elim (fun j => M a j * Z.lift v (D (.inl j))) fun b => 0 - if b = a then Z.lift v (D (.inr a)) else 0
    have h : ∀ j, Limited 𝒰 (x j) ∧ ∀ i, (x j i).On Qᶜ
      | .inl j => ⟨(lM a j).mul (L _), fun i => ((oM (a, j) i).mul (oL _ i)).mono dQ⟩
      | .inr b => by
        dsimp only [x, Sum.elim]; split
        exacts [⟨(Limited.const 0).sub (L _), fun i => .sub .zero ((oL _ i).mono dQ)⟩, ⟨(Limited.const 0).sub (.const 0), by simp⟩]
    have z : ∑ j, ((Z.jets v _).magnusAuxiliaryRingMap V (Z.frame (D (.inr a))) (x j)).comp ((Z.jet V v _ (D j)).comp (B j)) = 0 := by
      refine .trans ?_ ((Z.eq_of_jet V (v := v) (A := ∑ j, ((Z.jets v _).magnusAuxiliaryRingMap V (Z.frame _) (x j)).comp ((Z.jet V v _ (D j)).comp (B j))) (B := 0) ?_).trans
        (by ext1; simp))
      · simp only [Limit.comp_sum, ← Lin.Map.comp_assoc, Blow.one_comp V _ _ (h _).1]
      have z {d e d' e'} (α : Blow 𝒰 Z.copies Z.sites d e) (β : Blow 𝒰 Z.copies Z.sites d' e') :=
        α.magnus_limitOperator_eq_zero_of_tendsto V β (x := 0) (.const 0) (by simp [Deep.zero.len])
      simp only [Limit.comp_sum, ← Lin.Map.comp_assoc _ (Blow.magnusAuxiliaryRingMap ..), Z.jet_comp V v _ (h _).1]
      rw [Fintype.sum_sum_type, Fintype.sum_eq_single a fun b n => by simp [x, n, z]]
      have k (j) := Z.magnus_limitOperator_jets_read_mul V v (Z.jets v (D (.inl j))) (y := M a j * Z.lift v _) (one_mul (Z.lift v _) ▸ (hM a j).right (L (.inl j)))
        (hc a j).mem (L _) ((lM a j).mul (L _)) (D (.inr a))
      simp only [x, Sum.elim_inl, Sum.elim_inr, ite_true, mul_sub, mul_zero, Blow.magnus_limitOperator_sub V _ _ (x := 0) (.const 0) (O _ _).1, z, k,
        Lin.Map.comp_assoc, G, ← rel]
      ext1 u; simpa [← sub_eq_add_neg, sub_eq_zero] using congr($(G (.inr a) (D (.inr a))) u).symm
    have := H (Z.frame (D (.inr a))) {()} (fun _ => x) (fun _ => h) t
    rw [z] at this
    simpa [x, u, mul_assoc, Bop.len, ite_apply, ← sub_eq_add_neg] using this
  obtain ⟨Φ, r, h⟩ := make (ρ := A × J ⊕ A) (D := D) (E := E) (y := y) (P := Sum.elim (D <| .inl ·.2) (D <| .inr ·))
    (Q := Sum.elim (D <| .inr ·.1) (D <| .inr ·)) (p := Sum.elim (u <| .inl ·.2) fun a => ∑ j, M a j * u (.inl j))
    (q := Sum.elim (fun j => M j.1 j.2 * u (.inl j.2)) (u <| .inr ·)) (c := Sum.elim (fun j => c j.1 j.2) 1) (half_pos e) p (cS.union cQ) hD hE
    (fun j => ⟨(hy j).1, by
      have := H₁ (Z.jets v (D j)) j (N := 1) 1 (fun _ => ⟨.const 1, by simp⟩) (-Z.height v (D j))
      simp only [Finset.univ_unique, Finset.sup_singleton, Pi.one_apply, one_mul, ← Lin.Map.comp_assoc, jet, Blow.one_comp V _ _ (Z.limited_read ..)] at this
      rw [act_comp, len_of_le (Y := Lin.Map.act (Blow.magnusAuxiliaryRingMap ..) _) (I j)] at this
      exact (hy j).2 ▸ this⟩)
    (fun
      | .inl (a, j) => ⟨hD _, hD _, U _, (lM a j).mul (U _), let ⟨_, s, o⟩ := (hc a j).mem.sites;
        ⟨_, Set.inter_subset_right, s.mono Set.inter_subset_left, fun i x => (o i x).inter ((hc a j).mem.off i x)⟩, (hc a j).clear, by simpa using (hM a j).right (U _)⟩
      | .inr a => ⟨hD _, hD _, U' a, U _, ⟨∅, by simp⟩, Z.clear_one W,
          (sum a).subset (Z.pts_anti (hD _))⟩)
  refine ⟨fun j => Φ (D j) (u j), fun a x m => ?_, fun j => ⟨?_, Q, _, (h j).1, fun r F t f o => ?_⟩⟩
  · convert (null K 𝒰).add_mem ((null K 𝒰).sum_mem (t := .univ) fun j _ => r (.inl (a, j)) x m) (r (.inr a) x m) using 1
    ext1; simp
  · have := H₁ (Z.jets v (D j)) j (N := 1) _ (fun _ => O j (D j)) (θ j - Z.height v (D j))
    simp only [Finset.univ_unique, Finset.sup_singleton, G, act_comp, Pi.mul_apply, ← mul_assoc, Z.sum_read] at this
    filter_upwards [(h j).2, this.eventually_const_le (sub_lt_self _ (half_pos e))] with i a b
    rw [Pi.mul_apply, ← mul_assoc, Bop.len] at a; linarith
  · have T := H₁ (Z.jets v F) j (fun l => (fun i => mix (Z.block v F i) (r l i ∘ Z.pt v i)) * (Z.read v (D j) F * Z.lift v (D j)))
      (fun l => ⟨(Z.limited_jets v (f l) _).mul (O _ _).1, fun i =>
        .mul (.sum fun _ _ => .mul (((Z.blocks_sites ..).on _).mono (sR.trans dQ)) (o l i _)) ((O _ _).2 i)⟩) t
    simp only [Z.magnus_limitOperator_mix_mul V v _ (f _) (O _ _).1, Lin.Map.comp_assoc, G, act_comp] at T
    have this (i z) : (∑ k, Z.block v F i k) * mix (Z.block v F i) z = mix (Z.block v F i) z := by
      simpa [mix_const] using (Z.blocks v F i).mix_mul_mix (x := fun _ => 1) (by simp) z
    simpa only [Pi.mul_apply, ← mul_assoc, this] using T

theorem Twigs.strong (T : Z.Twigs) (hW : T.walls ⊆ W) :
    ∃ s : J ⊕ A → I → X → Bop K, (∀ a, ∀ x ∈ Z.pts W, (fun i => ∑ j, c a j i (x i) * s (.inl j) i (x i) - s (.inr a) i (x i)) ∈ null K 𝒰) ∧
      ∀ j, T.Frac v (D j) (s j) ∧ (∀ᶠ i in 𝒰, len ((Z.jet V v _ (D j)).act ((B j).act (ball 0))) (ball (θ j - Z.height v (D j))) ≤
          Z.unit * volume (D j) * (Z.mass v i fun l => (s j i (Z.pt v i l)).len (θ j - Z.height v (D j))) + ε) ∧
        ∃ (N : ℕ) (r : Fin N → I → X → Bop K), (∀ l, Z.Integral v (E j) (r l) ∧ ∀ i, Off S (r l i)) ∧
          Z.unit * volume (E j) * (Z.value V v (s j)).len (θ j - Z.height v (D j)) ≤ len (Finset.univ.sup fun l =>
            (rep _ (Z.value V v (r l))).act ((Z.jet V v _ (D j + E j)).act ((B j).act (ball 0)))) (ball (θ j - Z.height v (D j + E j))) + ε := by
  refine (Stages.strong V E e p cS hD hE hB hc rel (T.make v hW)).imp fun s h => ⟨h.1, fun j => ?_⟩
  obtain ⟨lo, Q, u, ⟨f, N, r, F, l⟩, t⟩ := h.2 j
  exact ⟨f, lo, N, r, fun l => ⟨(F l).1, fun i => ((F l).2 i).left⟩, le_of_tendsto_of_tendsto ((Z.tendsto_len_value V v (Z.fine (T.mem f)) _).const_mul _)
    ((t r _ _ (fun l => Z.fine (F l).1.1) fun l i => ((F l).2 i).right).add_const ε) (l.mono fun i l => l.trans (by simp [e.le]))⟩

end Stages
end SteinbergForms.Filling

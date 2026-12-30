import Gln.GaussianModel.RankTwo.Heights.LimitLinearSeries.ApproximateInclusions
import Gln.GaussianModel.RankTwo.Heights.TaylorLayers.Defs
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.ReducedTests

noncomputable section
namespace RankTwoForms.Heights.Thick
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField
variable {ι κ α β : Type} [Finite ι] [Finite κ] [Finite α]

theorem exists_copies_extend {S U T : Set Site} {c : ℕ → Equiv.Perm Site} (h : Copies S U c) (cS : S.Countable) (cU : U.Countable) (cT : T.Countable) (d : Disjoint S T) :
    ∃ γ : ℕ → Equiv.Perm Site, Copies S (U ∪ T) γ ∧ ∀ i, ∀ s ∈ S ∪ U, c i s = γ i s := by
  obtain ⟨g, new, -⟩ := exists_copies ℕ cS (cU.union cT) cS (h.disjoint.union_right d)
  obtain ⟨k, fix, e⟩ := (new.mono le_rfl Set.subset_union_left).exists_conj h cS cU
  exact ⟨(k * g ·), ⟨fun i s m => by simp [new.fix i s m, fix s m], new.disjoint, fun i j n => by
    simpa only [Equiv.Perm.coe_mul, Set.image_comp, Set.disjoint_image_iff k.injective] using new.pairwise n⟩, fun i s m => (e i s m).symm⟩

variable (α) in
def piInr : Mat (α × Unit) (α × (Unit ⊕ Unit)) := .pi fun _ => .inr

section
variable {k k' : Lin} [Tensor k] [Tensor k'] (Z : k.Sub (α × Unit)) (n : α → β) (g : α → Equiv.Perm Site)

@[simp] theorem rk_map_piInr : rk (Z.map (piInr α)) = rk Z := rk_map_eq fun x _ h => funext fun p => by simpa [piInr] using congrFun h (p.1, .inr p.2)

theorem point_map_piInr (x : Galois.Point k k') : x (Z.map (piInr α)) = (x Z).map (piInr α) := (eq_of_le_of_rk_le (x.map_le ..) (by simp)).symm

theorem point_tuple (x : Galois.Point k k') (X : β → k.Sub ι) : x (tuple n g X) = tuple n g fun b => x (X b) := by simp [tuple]

theorem rankModulo_map_piInr_tuple (Φ : β → k.Sub (Unit ⊕ Unit)) : exc (Z.map (piInr α)) (tuple n g Φ) = rk Z - rk ((tuple n g fun b => (Φ b).relImage ⊥) ⊓ Z) := by
  have (R : k.Sub (Unit ⊕ Unit)) : R.relImage ⊥ = R.comap .inr := by ext; simp [Lin.Sub.Rel]
  rw [excess_eq_rank_sub_rank_inf₂, ← map_inf_comap, rk_map_piInr, rk_map_piInr, inf_comm]; simp [tuple, this, piInr, pi_comap]

end

variable {K : Lin} [Tensor K] [ValuedField K] {T : Set Site} {e ε θ s v : ℝ}

theorem len_transfer {Γ : K.Mod κ} {p q : Mat κ Unit} {Z Z' : K.Sub Unit} {R R' : α → K.Mod Unit} {D : K.Mod (α × Unit)} (d : D ≤ ball 0)
    (w : ball 0 ≲ pi R) (w' : ball 0 ≲ pi R') (l : Γ.map p ≤ lat Z) (l' : Γ.map q ≤ lat Z') (fill : LenLe e (lat Z') (Γ.map q))
    (image : ∀ a, LenLe e (((R a).comap p ⊓ Γ).map q) (R' a)) (o : Lies Tᶜ D) (γ : Lies T Γ) (z : On T Z) (z' : On T Z') :
    len (lat Z' • D) (pi R') ≤ len (lat Z • D) (pi R) + 2 * Nat.card α * e := by
  have := Fintype.ofFinite α
  let f (p : Mat κ Unit) : Mat (κ × α × Unit) (α × Unit) := (Mat.pull ((), ·)).comp (p.left _)
  have eq (p) : Γ.map p • D = (Γ ⊡ D).map (f p) := by rw [smul_eq_product, reindex_eq_map, map_product p, Lin.Sub.map_map]; rfl
  have le : Γ ⊡ D ≤ Γ.left _ := (product_mono_right d).trans (by simp)
  have sub : (Γ ⊡ D ⊓ (pi R).comap (f p)).map (f q) ≤ pi fun a => ((R a).comap p ⊓ Γ).map q := map_le_iff.2 fun x m => by
    have h := le m.1
    simp [f] at m h ⊢
    exact fun a => ⟨fun k => x (k, a, ()), ⟨m.2 a, h a ()⟩, rfl⟩
  have k := smul_le_left (Y := D) l; have k' := smul_le_left (Y := D) l'
  have b := smul_le_self (Y := D) (lat_le_ball Z); have b' := smul_le_self (Y := D) (lat_le_ball Z')
  have u : Γ.map p • D ≲ pi R := by within
  have u' : Γ.map q • D ≲ pi R' := by within
  have i := Within.pi fun a => (image a).within
  have h₁ : len (Γ.map q • D) (pi R') ≤ len (Γ.map p • D) (pi R) + Nat.card α * e := by
    rw [eq] at u u'
    have a := map_within_iff.1 u; have a' := map_within_iff.1 u'
    rw [eq, eq, len_map _ _ _ u, len_map _ _ _ u']
    refine (len_mono_right _ inf_le_right (a.inf a')).trans ?_
    grw [len_inf_eq _ _ _ (a.inf a'), ← len_map (f q) _ _ (sub.trans_within i), len_mono_left sub _ i, len_pi _ _ fun a => (image a).within]
    simpa using Finset.sum_le_sum (s := .univ) fun a _ => (image a).le
  have h₂ : len (lat Z' • D) (Γ.map q • D) ≤ e * Nat.card α := by
    rw [len_smul_left _ _ D fill.within]
    exact mul_le_mul fill.le ((freeRk_le D).trans (by simpa using rk_mono (le_top (a := span D)))) (freeRk_nonneg D) ((len_nonneg ..).trans fill.le)
  have j : lat Z' • D ≲ Γ.map q • D := fill.within.imp fun t h => by simpa using smul_le_left (Y := D) h
  linarith [len_triangle _ _ _ j u', len_mono_left k (pi R)]

theorem lenLe_image_off {Γ : K.Mod κ} {p q : Mat κ Unit} {Z : K.Sub Unit} {R : K.Mod Unit} (l : Γ.map p ≤ lat Z) (l' : Γ.map q ≤ ball 0)
    (fill : LenLe e (lat Z) (Γ.map p)) (image : LenLe e (((ball θ : K.Mod Unit).comap p ⊓ Γ).map q) R) (o : Lies Tᶜ R) (γ : Lies T Γ) (z : On T Z) :
    LenLe (e + e) ((R.comap p ⊓ Γ).map q) R := by
  have a : LenLe e (lat Z * (R ⊓ ball 0)) (Γ.map p * (R ⊓ ball 0)) := by
    refine ⟨fill.within.imp fun t h => by simpa using smul_le_left (Y := R ⊓ ball 0) h, ?_⟩
    rw [len_mul_left _ _ _ fill.within]
    exact (mul_le_of_le_one_right (len_nonneg ..) ((freeRk_le _).trans ((rk_mono le_top).trans (by simp)))).trans fill.le
  have b := LenLe.inf_right ⟨a.within.comap p, (len_comap_le p _ _ a.within).trans a.le⟩ Γ
  refine (LenLe.of_le_left ⟨b.within.map q, (len_map_le q _ _ b.within).trans b.le⟩ (Lin.Sub.map_mono _ (le_inf (c := R.comap p ⊓ Γ) (fun x m => ?_) inf_le_right))).trans
    (((image.sup_left R).trans_le (sup_idem R).le).of_le_left ?_)
  · have := l (mem_map.2 ⟨x, m.2, rfl⟩)
    rw [show lat Z * (R ⊓ ball 0) = _ from lat_smul, pow_unit]; exact ⟨⟨m.1, this.2⟩, this.1⟩
  have eq (p : Mat κ Unit) : Γ.map p * (R ⊓ ball 0) = ((R ⊓ ball 0) • Γ).map p := by rw [mul_comm, ← smul_map p]; rfl
  have le : ((R ⊓ ball 0) • Γ).map q ≤ R := eq q ▸ (smul_le_self (Y := R ⊓ ball 0) l').trans inf_le_left
  rw [eq, Lin.Sub.comap_map, sup_inf_assoc_of_le _ (smul_le_self inf_le_right), Lin.Sub.map_sup]
  exact sup_le_sup le (Lin.Sub.map_mono _ (inf_le_inf_right _ (Lin.Sub.comap_mono _ bot_le)))

open FinModule

theorem mul_excMod_piInr (p : 0 < s) (A : α → K.Sub (Unit ⊕ Unit)) (Z : K.Sub (α × Unit)) :
    s * excMod s (Z.map (piInr α)) (pi A) = len (twist (θ - s) (lat Z)) (pi (presented θ v A).rel) := by
  have this (R : K.Mod (Unit ⊕ Unit)) : R.relImage (ball θ) ⊔ ball θ = (R ⊔ ball θ).comap .inr := by
    rw [← bot_sup_eq (ball θ : K.Mod Unit)]; nth_rw 2 [bot_sup_eq]
    rw [← relImage_sup_prod, ball_prod]; ext; simp [Lin.Sub.Rel]
  have e : pi (presented θ v A).rel = twist (θ - s) ((sub (pi A) ⊔ ball s).comap (piInr α)) := by simp [presented, this, piInr, pi_comap, pi_sup]
  rw [e, len_twist _ _ _, ← len_map _ _ _, ← lat_map (point_map_piInr Z red), mul_excMod _ _]

variable {Φ Ψ : β → K.Sub (Unit ⊕ Unit)} {pad U : Set Site} (h : Alike pad ε (presented θ v Φ) (presented θ v Ψ)) {b : β} (zero : Φ b = ⊥ ∧ Ψ b = ⊥)
include h zero

theorem exists_sites_of_alike : ∃ T : Set Site, T.Countable ∧ Disjoint pad T ∧ ∀ (α : Type) [Finite α] (A B : α → K.Sub _) (Z : K.Sub _) (s),
    (∀ a, (∃ (n : β) (g : Equiv.Perm Site), (∀ x ∈ T, g x = x) ∧ A a = perm g (Φ n) ∧ B a = perm g (Ψ n)) ∨ On Tᶜ (A a) ∧ B a = A a) → On Tᶜ Z → 0 < s → s ≤ θ →
      s * |excMod s (Z.map (piInr α)) (pi A) - excMod s (Z.map (piInr α)) (pi B)| ≤ 4 * Nat.card α * (ε / v) := by
  obtain ⟨S, Z₁, Z₂, Γ, sub, y, y', z₁, z₂, γ, pos, same, le, fst, snd, image, preimage⟩ := h
  obtain ⟨T₁, s₁, c₁, z₁⟩ := On.exists_countable z₁
  obtain ⟨T₂, s₂, c₂, z₂⟩ := On.exists_countable z₂
  obtain ⟨T₃, s₃, c₃, γ⟩ := ValuedField.Lies.exists_countable γ
  refine ⟨T₁ ∪ T₂ ∪ T₃, (c₁.union c₂).union c₃, by sites, fun α _ A B Z s each z p l => ?_⟩
  have r := mul_right_cancel₀ (right_ne_zero_of_mul pos.ne') same
  have lattice (Φ : β → K.Sub _) (Z) : ((presented θ v Φ).times Z).lattice = lat Z := by simp [lat, inf_comm]
  simp only [lattice, Lin.Sub.prod, le_inf_iff, ← map_le_iff] at le fst snd
  have d : twist (θ - s) (lat Z) ≤ ball 0 := (twist_le _ (sub_nonneg.2 l)).trans (lat_le_ball Z)
  have w (A : α → K.Sub _) : ball 0 ≲ pi (presented θ v A).rel := ball_within (s := θ) (by rw [← pi_ball, pi_le_pi]; simp) _
  have cancel {Φ : β → K.Sub _} {A : α → K.Sub _} {Z' : K.Sub Unit} (y : (presented θ v Φ).Lies S) (o : On (T₁ ∪ T₂) Z')
      (each : ∀ a, (∃ (n : β) (g : Equiv.Perm Site), (∀ x ∈ T₁ ∪ T₂ ∪ T₃, g x = x) ∧ A a = perm g (Φ n)) ∨ On (T₁ ∪ T₂ ∪ T₃)ᶜ (A a)) :
      len (lat Z' • twist (θ - s) (lat Z)) (pi (presented θ v A).rel) = rk Z' * (s * excMod s (Z.map (piInr α)) (pi A)) := by
    have : ValuedField.Lies (T₁ ∪ T₂)ᶜ (pi (presented θ v A).rel) := Class.pi _ fun a => by
      obtain ⟨n, g, fix, e⟩ | o := each a
      · simpa [e, Set.image_compl_eq g.bijective, Site.image_of_fix fun x m => fix x (.inl m), -Set.compl_union] using
          ValuedField.Lies.image (ValuedField.Lies.mono (y.rel n) (Set.subset_compl_comm.1 (Set.union_subset s₁ s₂))) g
      · clear * - o; rw [presented_rel]; sites
    clear each; rw [mul_excMod_piInr (θ := θ) (v := v) p, ← freeRk_lat, ← len_smul_right _ _ _ (d.trans_within (w A)), lat_smul, lat_smul, len_inf_of_le inf_le_right]
  have n := fst.nonneg
  have h₁ := len_transfer (T := T₁ ∪ T₂ ∪ T₃) d (w A) (w B) le.1 le.2 (snd.mono (le_add_of_nonneg_right n)) (fun a => by
    obtain ⟨n, g, fix, e⟩ | ⟨o, e⟩ := each a
    · refine LenLe.mono ?_ (le_add_of_nonneg_right fst.nonneg)
      simpa [e, relImage, ValuedField.Lies.fixed γ fun x m => fix x (.inr m)] using (image n).move g
    · simp only [presented_rel, e]
      exact lenLe_image_off (T := T₁ ∪ T₂ ∪ T₃) (θ := θ) le.1 (le.2.trans (lat_le_ball _)) fst
        (LenLe.trans_le (by simpa [zero, relImage] using image b) le_sup_right) (by sites) (by sites) (by sites)) (by sites) (by sites) (by sites) (by sites)
  have h₂ := len_transfer (T := T₁ ∪ T₂ ∪ T₃) d (w B) (w A) le.2 le.1 (fst.mono (le_add_of_nonneg_right n)) (fun a => by
    obtain ⟨n, g, fix, e⟩ | ⟨o, e⟩ := each a
    · refine LenLe.mono ?_ (le_add_of_nonneg_right fst.nonneg)
      simpa [e, relImage, relPreimage, ValuedField.Lies.fixed γ fun x m => fix x (.inr m)] using (preimage n).move g
    · simp only [presented_rel, e]
      exact lenLe_image_off (T := T₁ ∪ T₂ ∪ T₃) (θ := θ) le.2 (le.1.trans (lat_le_ball _)) snd
        (LenLe.trans_le (by simpa [zero, relImage, relPreimage] using preimage b) le_sup_right) (by sites) (by sites) (by sites)) (by sites) (by sites) (by sites) (by sites)
  rw [cancel y (On.inl z₁) fun a => (each a).imp (fun ⟨n, g, f, e, _⟩ => ⟨n, g, f, e⟩) And.left,
    cancel y' (On.inr z₂) fun a => (each a).imp (fun ⟨n, g, f, _, e⟩ => ⟨n, g, f, e⟩) fun h => h.2 ▸ h.1, ← r, presented_unit] at h₁ h₂
  refine le_of_mul_le_mul_left ?_ ((rk_nonneg Z₁).lt_of_ne' (left_ne_zero_of_mul pos.ne'))
  obtain h | h := abs_choice (excMod s (Z.map (piInr α)) (pi A) - excMod s (Z.map (piInr α)) (pi B)) <;> rw [h]
  exacts [by linear_combination h₂, by linear_combination h₁]

theorem exists_sites_of_copies {c : ℕ → Equiv.Perm Site} (copies : Copies pad U c) (cp : pad.Countable) (cU : U.Countable)
    (on : ∀ n, On (pad ∪ U) (Φ n) ∧ On (pad ∪ U) (Ψ n)) (m : ℕ) : ∃ T : Set Site, T.Countable ∧ Disjoint pad T ∧
    ∀ (α : Type) [Finite α] (i : α → ℕ) (n : α → β) (g : α → Equiv.Perm Site) (Z : K.Sub _) (s), (∀ a, i a < m) → (∀ a, ∀ x ∈ T, g a x = x) → On Tᶜ Z → 0 < s → s ≤ θ →
      s * |excMod s (Z.map (piInr α)) (pi fun a => perm (g a) (perm (c (i a)) (Φ (n a)))) -
        excMod s (Z.map (piInr α)) (pi fun a => perm (g a) (perm (c (i a)) (Ψ (n a))))| ≤ m * (4 * Nat.card α * (ε / v)) := by
  obtain ⟨T, cT, d, one⟩ := exists_sites_of_alike h zero
  obtain ⟨γ, new, eq⟩ := exists_copies_extend copies cp cU cT d
  simp only [fun i n => On.congr (on n).1 (eq i), fun i n => On.congr (on n).2 (eq i)]
  refine ⟨⋃ j, γ j '' (U ∪ T), Set.countable_iUnion fun _ => (cU.union cT).image _, Set.disjoint_iUnion_right.2 new.shared, fun α _ i n g Z s lt fix z p l => ?_⟩
  replace fix (a j) : ∀ x ∈ γ j '' (U ∪ T), g a x = x := fun x m => fix a x (Set.mem_iUnion_of_mem j m)
  let f (j : ℕ) := excMod s (Z.map (piInr α)) (pi fun a => perm (g a) (perm (γ (i a)) (if i a < j then Ψ (n a) else Φ (n a))))
  suffices ∀ j, dist (f j) (f (j + 1)) ≤ 4 * Nat.card α * (ε / v) / s by
    rw [← le_div_iff₀' p, mul_div_assoc]; simpa [f, lt, Real.dist_eq] using dist_le_range_sum_of_dist_le (f := f) m fun _ => this _
  intro j
  have off {ι} [Finite ι] {Z : K.Sub ι} (z : On (γ j '' (U ∪ T))ᶜ Z) : On Tᶜ (perm (γ j)⁻¹ Z) := by
    rw [← on_image_perm (g := γ j), perm_perm_inv, Set.image_compl_eq (γ j).bijective]; exact On.mono z (by gcongr; simp)
  rw [le_div_iff₀' p, Real.dist_eq]
  simp only [f, ← excMod_perm (Z.map _) _ s (γ j)⁻¹, Hom.map_map, Lax.map_pi]
  refine one α _ _ _ s (fun a => ?_) (off (On.mono z (Set.compl_subset_compl.2 (Set.subset_iUnion_of_subset j le_rfl)))) p l
  obtain rfl | ne := eq_or_ne (i a) j
  · exact .inl ⟨n a, (γ (i a))⁻¹ * g a * γ (i a), fun x m => by simp [fix a (i a) _ ⟨x, .inr m, rfl⟩], by simp [perm_mul]⟩
  refine .inr ⟨off ?_, by simp only [show i a < j + 1 ↔ i a < j by omega]⟩
  rw [← Site.image_of_fix (fix a j), ← Set.image_compl_eq (g a).bijective, on_image_perm]
  refine On.compl (On.copy (T := U ∪ T) ?_ (new.fix _)) ((new.shared j).symm.union_right (new.pairwise ne.symm))
  rw [← Set.union_assoc]; split_ifs; exacts [On.inl (on _).2, On.inl (on _).1]

end RankTwoForms.Heights.Thick

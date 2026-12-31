import Gln.Reciprocity.FontaineMazur.Ground.Subquotient.Subquotient

noncomputable section

open Set Function MetricLattice

namespace FontaineMazurTheory

open Bundle

variable {Λ : DepthSpace} {E : Bundle Λ} {lo hi : E.Sub} {r : ℝ}

namespace Induced

@[reducible] def metric (L : Type*) [Lattice L] [ValuedLattice L] : MetricLattice L where
  __ := ‹ValuedLattice L›
  dist a b := relVal a b + relVal b a
  dist_self _ := by simp [relVal]
  dist_comm _ _ := add_comm ..
  dist_triangle a b c := by linarith [relVal_triangle a b c, relVal_triangle c b a]
  eq_of_dist_eq_zero {a b} (h : relVal a b + relVal b a = 0) := by
    apply le_antisymm <;> rw [← relVal_nonpos_iff] <;> linarith [relVal_nonneg a b, relVal_nonneg b a]
  dist_eq a b := show relVal a b + relVal b a = _ by rw [relVal_eq_val_sup_sub a, relVal, inf_comm]; ring

theorem exists_subspaces (le : lo ≤ hi) (pos : 0 < r) : ∃ (L : Type) (_ : CompleteMetricLattice L)
    (sub : LatticeHom L E.Sub), sub ⊥ = lo ∧ sub ⊤ = hi ∧ range sub = Icc lo hi ∧ IsUniformEmbedding sub ∧
    ∀ X, val (sub X) = val lo + r * val X := by
  obtain ⟨L, _, _, sub, bot, top, inj, range⟩ : ∃ (L : Type) (_ : Lattice L) (_ : BoundedOrder L)
      (sub : LatticeHom L E.Sub), sub ⊥ = lo ∧ sub ⊤ = hi ∧ Injective sub ∧ range sub = Icc lo hi :=
    have := Fact.mk le
    ⟨Icc lo hi, inferInstance, inferInstance, ⟨⟨Subtype.val, fun _ _ => rfl⟩, fun _ _ => rfl⟩, rfl, rfl,
      Subtype.val_injective, Subtype.range_val⟩
  obtain ⟨_, hv⟩ : ∃ _ : MetricLattice L, ∀ X, val X = (val (sub X) - val lo) / r := by
    refine ⟨@metric L _ ⟨fun X => (val (sub X) - val lo) / r, fun X Y => ?_, fun X Y h => ?_⟩, fun _ => rfl⟩
    · rw [map_sup, map_inf]; linear_combination val_sup_add_val_inf (sub X) (sub Y) / r
    · have := val_strictMono ((OrderHomClass.mono sub).strictMono_of_injective inj h)
      dsimp only; gcongr
  have hval (X) : val (sub X) = val lo + r * val X := by rw [hv]; field_simp; ring
  have uniform : IsUniformInducing sub := isUniformInducing_of_dist pos fun X Y => by
    simp only [MetricLattice.dist_eq, ← map_sup, ← map_inf, hval]; ring
  have := uniform.completeSpace (range ▸ isClosed_Icc.isComplete)
  exact ⟨L, .ofBounded L (by simp [hv, bot]), sub, bot, top, range, ⟨uniform, inj⟩, hval⟩

theorem exists_lattices (le : lo ≤ hi) (pos : 0 < r) : ∃ (L : Type) (_ : Lattice L) (_ : MetricLattice L)
    (q : E.Lat → L), Induced lo hi r q ∧ ∀ Y, val (q Y) = (Y.vol hi - Y.vol lo) / r := by
  obtain ⟨L, _, q, surj, iff, sup, inf⟩ : ∃ (L : Type) (_ : Lattice L) (q : E.Lat → L), Surjective q ∧
      (∀ Y Z, q Y ≤ q Z ↔ germ lo hi Y ≤ germ lo hi Z) ∧ (∀ Y Z, q (hi.cut Y Z) = q Y ⊔ q Z) ∧
      ∀ Y Z, q (lo.cut (Y ⊔ Z) Z ⊓ Y) = q Y ⊓ q Z := by
    let L : Sublattice (Germs E) := ⟨range (germ lo hi),
      by rintro _ ⟨Y, rfl⟩ _ ⟨Z, rfl⟩; exact ⟨_, germ_sup le Y Z⟩,
      by rintro _ ⟨Y, rfl⟩ _ ⟨Z, rfl⟩; exact ⟨_, germ_inf le Y Z⟩⟩
    exact ⟨L, inferInstance, fun Y => ⟨_, Y, rfl⟩, fun a => a.2.imp fun _ => Subtype.ext, fun _ _ => .rfl,
      fun Y Z => Subtype.ext (germ_sup le Y Z), fun Y Z => Subtype.ext (germ_inf le Y Z)⟩
  obtain ⟨v, hv⟩ : ∃ v : L → ℝ, ∀ Y, v (q Y) = (Y.vol hi - Y.vol lo) / r := by
    refine ⟨extend q _ 0, FactorsThrough.extend_apply (fun Y Z h => ?_) _⟩
    rw [vol_of_germ_eq_inf le (inf_of_le_right ((iff _ _).1 h.le)).symm, (germ_le_iff le).1 ((iff _ _).1 h.ge),
      sub_zero]
  have rel (Y Z) : v (q Y) - v (q Y ⊓ q Z) = mapLength hi Y lo Z / r := by
    rw [← inf, hv, hv, vol_of_germ_eq_inf le (germ_inf le Y Z)]; ring
  refine ⟨L, inferInstance, @metric L _ ⟨v, surj.forall₂.2 fun Y Z => ?_, surj.forall₂.2 fun Y Z h => ?_⟩, q,
    @Induced.mk _ _ _ _ (_) _ _ _ _ le pos surj fun Y Z => ?_, hv⟩
  · rw [← sup, hv, hv Z, vol_of_germ_eq_sup le (germ_sup le Y Z)]; linear_combination -rel Y Z
  · rw [← sub_pos, ← inf_of_le_right h.le, rel]
    exact div_pos ((mapLength_nonneg ..).lt_of_ne' fun e => h.not_ge ((iff _ _).2 ((germ_le_iff le).2 e))) pos
  · exact (congrArg (r * ·) (rel Y Z)).trans (mul_div_cancel₀ _ pos.ne')

variable {L : Type} [Lattice L] [MetricLattice L] {q : E.Lat → L}

theorem exists_twist (h : Induced lo hi r q) : ∃ _ : AddAction Λ L, ∀ (δ : Λ) Y, δ +ᵥ q Y = q (δ +ᵥ Y) := by
  obtain ⟨v, hv⟩ : ∃ _ : VAdd Λ L, ∀ (δ : Λ) Y, δ +ᵥ q Y = q (δ +ᵥ Y) :=
    ⟨⟨fun δ => extend q (fun Y => q (δ +ᵥ Y)) id⟩, fun δ => FactorsThrough.extend_apply (fun Y Z e => by
      simpa only [le_antisymm_iff, h.le_iff_mapsInto, mapsInto_vadd] using e) _⟩
  exact ⟨h.surj.addAction q fun _ _ => (hv _ _).symm, hv⟩

theorem exists_cut (h : Induced lo hi r q) {S : E.Sub} (hS : S ∈ Icc lo hi) :
    ∃ c : L → L → L, ∀ Y Z, c (q Y) (q Z) = q (S.cut Y Z) :=
  ⟨fun a b => q (S.cut (surjInv h.surj a) (surjInv h.surj b)), fun Y Z => by
    simp only [h.eq_iff, germ_cut hS.1 hS.2, h.eq_iff.1 (surjInv_eq h.surj (q _))]⟩

end Induced

open Induced in
theorem exists_subquotient {S' S : E.Sub} (le : S' ≤ S) (h' : S'.FinDeg) (h : S.FinDeg) {ratio : ℝ}
    (pos : 0 < ratio) (shift : ℝ) : ∃ (A : Bundle Λ) (e : Subquotient A E),
    e.sub ⊥ = S' ∧ e.sub ⊤ = S ∧ e.ratio = ratio ∧ e.shift = shift := by
  obtain ⟨M, _, sub, rfl, rfl, range, uniform, hval⟩ := exists_subspaces le pos
  obtain ⟨L, _, _, q, ind, hq⟩ := exists_lattices le pos
  obtain ⟨_, twist⟩ := ind.exists_twist
  have mem (X) : sub X ∈ Icc (sub ⊥) (sub ⊤) := range ▸ mem_range_self X
  choose cut hcut using fun X => ind.exists_cut (mem X)
  choose res hres using fun T : E.Sub => (range.ge ⟨le_sup_right, sup_le inf_le_right le⟩ :
    ∃ X, sub X = T ⊓ sub ⊤ ⊔ sub ⊥)
  obtain ⟨W, hW⟩ : ∃ W : E.Lat, ∀ T, W.deg T = T.deg - shift * val T := by
    obtain ⟨δ, -, one⟩ := exists_size_eq Λ zero_le_one
    exact ⟨-(shift • δ) +ᵥ E.o, by simp [one, sub_eq_add_neg]⟩
  have val_o : val (q E.o) = 0 := by simp [hq]
  let A : Bundle Λ :=
  { Sub := M, Lat := L, o := q E.o, val_o, cut' := cut, FinDeg' X := (sub X).FinDeg
    deg' X := (W.deg (sub X) - W.deg (sub ⊥)) / ratio
    vadd_inf' δ := ind.surj.forall₂.2 fun Y Z => by
      simp only [ind.inf_eq, twist, Lat.vadd_inf, Lat.vadd_sup, Sub.vadd_cut]
    inf_vadd' δ η := ind.surj.forall.2 fun Y => by
      simp only [twist, ind.inf_eq, ind.eq_iff, germ_inf le, germ_inf_vadd le]
    val_vadd' δ := ind.surj.forall.2 fun Y => by
      simp only [twist, hq, Lat.vadd_vol, hval ⊤]; field_simp; ring
    bounded' := ind.surj.forall.2 fun Y => Y.exists_boundedBy.imp fun δ b => by
      simpa only [twist] using ⟨b.1, ind.mono b.2, ind.mono b.3⟩
    isComplete_Icc' := ind.isComplete_Icc
    cut_eq' X := by
      simp only [ind.surj.forall, hcut, ind.inf_eq, ind.sup_eq, ind.eq_iff, ind.le_iff, germ_sup le, germ_inf le]
      intro Y Z Y₀ Z₀ h₁ h₂ h₃
      simp only [germ_cut (mem X).1 (mem X).2]
      rw [inf_comm (_ ⊔ _), ← inf_sup_assoc_of_le _ h₁, sup_assoc, sup_of_le_right h₃, inf_left_comm,
        inf_of_le_left h₂]
    vadd_cut' δ X := ind.surj.forall₂.2 fun Y Z => by simp only [twist, hcut, Sub.vadd_cut]
    cut_mono' := ind.surj.forall₂.2 fun Y Z X X' hX => by
      simpa only [hcut] using ind.mono (Sub.cut_mono_left (OrderHomClass.mono sub hX) Y Z)
    val_cut' X δ hδ := by
      have := ind.val_cut (mem X).1 (mem X).2 (Lat.le_vadd hδ E.o)
      rw [val_o, Sub.val_cut_o _ hδ, Sub.val_cut_o _ hδ, hval X] at this
      rw [twist, hcut]
      exact mul_left_cancel₀ pos.ne' (by linarith)
    finDeg_bot' := h'
    finDeg_top' := h
    finDeg_sup' a b := by simpa using a.sup b
    finDeg_inf' a b := by simpa using a.inf b
    deg_bot' := by simp
    dense' := by
      have cont : Continuous res := uniform.isEmbedding.continuous_iff.2 (by simp only [comp_def, hres]; fun_prop)
      have surj : Surjective res := fun X => ⟨sub X, uniform.injective (by
        rw [hres, inf_of_le_left (mem X).2, sup_of_le_left (mem X).1])⟩
      exact surj.denseRange.dense_of_mapsTo cont E.dense_finDeg fun T hT => by
        simpa [hres] using (Sub.FinDeg.inf hT h).sup h'
    isClosed' a := by
      simp only [le_div_iff₀ pos, le_sub_iff_add_le]
      exact (W.isClosed_le_deg _).preimage uniform.isEmbedding.continuous
    bddAbove' := W.exists_deg_le.elim fun C hC => ⟨(C - W.deg (sub ⊥)) / ratio, fun X hX => by
      gcongr; exact hC _ hX⟩
    liouville' {X X' δ} hX hX' hδ := by
      have := liouville hX hX' hδ
      rw [contact, lengthMod, Sub.red, Sub.red, ← ind.relVal_cut (mem X).2 (mem X').1 le_rfl (Lat.neg_vadd_le hδ _),
        show relVal (sub X) (sub X') = ratio * relVal X X' by
          rw [relVal, relVal, ← map_inf, hval X, hval (X ⊓ X')]; ring] at this
      simp only [twist, hcut, hW, map_sup, map_inf]
      rw [← add_div, ← add_div, div_add' _ _ _ pos.ne', div_le_div_iff_of_pos_right pos]
      linear_combination this + shift * val_sup_add_val_inf (sub X) (sub X') }
  refine ⟨A, ⟨ratio, shift, pos, sub, res, q, hres, hval, .rfl, fun {X : M} _ => ?_, ind.surj, rfl,
    fun _ _ => (twist _ _).symm, fun _ _ _ => (hcut _ _ _).symm, ind.relVal_eq⟩, rfl, rfl, rfl, rfl⟩
  change (sub X).deg = (sub ⊥).deg + ratio * ((W.deg (sub X) - W.deg (sub ⊥)) / ratio + shift * val X)
  rw [hW, hW, hval X]; field_simp; ring

end FontaineMazurTheory

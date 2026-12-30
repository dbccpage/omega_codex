import Gln.Reciprocity.FontaineMazur.Ground.Embedding
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Contact

noncomputable section

open Set MetricLattice

namespace FontaineMazurTheory.Bundle.Lat

variable {Λ : DepthSpace} {E F P : Bundle Λ} {A B C D X Y Z Y' Z' : E.Lat} {V W : F.Lat} {δ η α β : Λ} {a : ℝ}
  {ι : Type*} {s : Finset ι} {d : ι → Λ}

theorem le_vadd_of_depth_le (h : Y ≤ δ +ᵥ Z) (le : δ ≤ η) : Y ≤ η +ᵥ Z := h.trans (vadd_le_vadd le le_rfl)

theorem le_vadd_trans (h : X ≤ δ +ᵥ Y) (h' : Y ≤ η +ᵥ Z) : X ≤ (δ + η) +ᵥ Z := by
  rw [add_vadd]; exact h.trans (vadd_le_vadd le_rfl h')

theorem sup_le_vadd_sup (h : Y ≤ δ +ᵥ Z) (h' : Y' ≤ δ +ᵥ Z') : Y ⊔ Y' ≤ δ +ᵥ (Z ⊔ Z') := by
  rw [vadd_sup]; exact sup_le_sup h h'

theorem inf_le_vadd_inf (h : Y ≤ δ +ᵥ Z) (h' : Y' ≤ δ +ᵥ Z') : Y ⊓ Y' ≤ δ +ᵥ (Z ⊓ Z') := by
  rw [vadd_inf]; exact inf_le_inf h h'

theorem cut_le_vadd_cut (S : E.Sub) (h : Y ≤ δ +ᵥ Z) (h' : Y' ≤ δ +ᵥ Z') : S.cut Y Y' ≤ δ +ᵥ S.cut Z Z' := by
  rw [Sub.vadd_cut]; exact Sub.cut_mono le_rfl h h'

theorem vadd_le_vadd_vadd (le : α ≤ η + β) (h : Y ≤ δ +ᵥ Z) : α +ᵥ Y ≤ (η + δ) +ᵥ β +ᵥ Z := by
  refine (vadd_le_vadd le h).trans_eq ?_
  rw [vadd_vadd, vadd_vadd, add_right_comm]

theorem map_le_vadd_map (e : Embedding E F) (h : Y ≤ δ +ᵥ Z) : e.lat Y ≤ δ +ᵥ e.lat Z :=
  e.lat_vadd δ Z ▸ OrderHomClass.mono e.lat h

theorem tensor_le_vadd_tensor (t : Tensor E F P) (h : Y ≤ δ +ᵥ Z) (h' : V ≤ η +ᵥ W) :
    t.lat Y V ≤ (δ + η) +ᵥ t.lat Z W := by
  rw [add_vadd, ← t.lat_vadd, ← t.vadd_lat]
  exact (Monotone.of_map_inf (f := (t.lat · V)) (t.inf_lat · · V) h).trans (Monotone.of_map_inf (t.lat_inf _) h')

structure Within (δ : Λ) (Y Z : E.Lat) : Prop where
  le : Y ≤ δ +ᵥ Z
  ge : Z ≤ δ +ᵥ Y

namespace Within

theorem refl (h : 0 ≤ δ) (Y : E.Lat) : Within δ Y Y := ⟨le_vadd h Y, le_vadd h Y⟩

theorem symm (h : Within δ Y Z) : Within δ Z Y := ⟨h.2, h.1⟩

theorem mono (h : Within δ Y Z) (le : δ ≤ η) : Within η Y Z :=
  ⟨le_vadd_of_depth_le h.1 le, le_vadd_of_depth_le h.2 le⟩

theorem trans (h : Within δ X Y) (h' : Within η Y Z) : Within (δ + η) X Z :=
  ⟨le_vadd_trans h.1 h'.1, add_comm η δ ▸ le_vadd_trans h'.2 h.2⟩

theorem depth_inf (h : Within δ Y Z) (h' : Within η Y Z) : Within (δ ⊓ η) Y Z := by
  constructor <;> rw [inf_vadd]
  exacts [le_inf h.1 h'.1, le_inf h.2 h'.2]

theorem sup (h : Within δ Y Z) (h' : Within δ Y' Z') : Within δ (Y ⊔ Y') (Z ⊔ Z') :=
  ⟨sup_le_vadd_sup h.1 h'.1, sup_le_vadd_sup h.2 h'.2⟩

theorem inf (h : Within δ Y Z) (h' : Within δ Y' Z') : Within δ (Y ⊓ Y') (Z ⊓ Z') :=
  ⟨inf_le_vadd_inf h.1 h'.1, inf_le_vadd_inf h.2 h'.2⟩

theorem cut (h : Within δ Y Z) (h' : Within δ Y' Z') (S : E.Sub) : Within δ (S.cut Y Y') (S.cut Z Z') :=
  ⟨cut_le_vadd_cut S h.1 h'.1, cut_le_vadd_cut S h.2 h'.2⟩

theorem vadd (h : Within δ Y Z) (le : |α - β| ≤ η) : Within (η + δ) (α +ᵥ Y) (β +ᵥ Z) :=
  ⟨vadd_le_vadd_vadd (sub_le_iff_le_add.1 ((le_abs_self _).trans le)) h.1,
    vadd_le_vadd_vadd (sub_le_iff_le_add.1 ((le_abs_self _).trans (abs_sub_comm α β ▸ le))) h.2⟩

theorem map (h : Within δ Y Z) (e : Embedding E F) : Within δ (e.lat Y) (e.lat Z) :=
  ⟨map_le_vadd_map e h.1, map_le_vadd_map e h.2⟩

theorem tensor (h : Within δ Y Z) (h' : Within η V W) (t : Tensor E F P) :
    Within (δ + η) (t.lat Y V) (t.lat Z W) := ⟨tensor_le_vadd_tensor t h.1 h'.1, tensor_le_vadd_tensor t h.2 h'.2⟩

theorem dist_le (h : Within δ Y Z) (nonneg : 0 ≤ δ) : dist Y Z ≤ size δ * E.dim := by
  have := val_mono (sup_le (inf_le_vadd_inf (le_vadd nonneg Y) h.1) (inf_le_vadd_inf h.2 (le_vadd nonneg Z)))
  rw [inf_idem, inf_idem, val_vadd] at this
  rw [MetricLattice.dist_eq]; linarith

theorem boundedBy (h : Within δ Y E.o) (nonneg : 0 ≤ δ) : Y.BoundedBy δ := ⟨nonneg, neg_vadd_le_iff.2 h.2, h.1⟩

end Within

theorem BoundedBy.within (h : Y.BoundedBy δ) : Within δ Y E.o := ⟨h.le, neg_vadd_le_iff.1 h.ge⟩

theorem mem_uIcc_of_within (disj : δ ⊓ η = 0) (h : Within δ A B) (h' : Within η A C) : B ⊓ C ≤ A ∧ A ≤ B ⊔ C :=
  ⟨le_of_disjoint disj (inf_le_left.trans h.2) (inf_le_right.trans h'.2),
    le_of_disjoint disj (h.1.trans (vadd_le_vadd le_rfl le_sup_left)) (h'.1.trans (vadd_le_vadd le_rfl le_sup_right))⟩

theorem rectangle (disj : δ ⊓ η = 0) (ab : Within δ A B) (cd : Within δ C D) (ac : Within η A C)
    (bd : Within η B D) : A ⊔ D = B ⊔ C ∧ A ⊓ D = B ⊓ C := by
  have a := mem_uIcc_of_within disj ab ac
  have b := mem_uIcc_of_within disj ab.symm bd
  have c := mem_uIcc_of_within disj cd ac.symm
  have d := mem_uIcc_of_within disj cd.symm bd.symm
  rw [inf_comm, sup_comm] at c d
  exact ⟨le_antisymm (sup_le a.2 d.2) (sup_le b.2 c.2), le_antisymm (le_inf b.1 c.1) (le_inf a.1 d.1)⟩

theorem val_rectangle (disj : δ ⊓ η = 0) (ab : Within δ A B) (cd : Within δ C D) (ac : Within η A C)
    (bd : Within η B D) : val A + val D = val B + val C := by
  obtain ⟨sup, inf⟩ := rectangle disj ab cd ac bd
  rw [← val_sup_add_val_inf, sup, inf, val_sup_add_val_inf]

def LEOn (δ : Λ) (Y Z : E.Lat) : Prop := ∃ η, δ ⊓ η = 0 ∧ Y ≤ η +ᵥ Z

structure AgreeOn (δ : Λ) (Y Z : E.Lat) : Prop where
  le : LEOn δ Y Z
  ge : LEOn δ Z Y

theorem leOn_of_le (h : 0 ≤ δ) (le : Y ≤ Z) : LEOn δ Y Z := ⟨0, inf_eq_right.2 h, by simpa⟩

theorem leOn_zero (Y Z : E.Lat) : LEOn 0 Y Z := (exists_le_vadd Y Z).imp fun _ h => ⟨inf_eq_left.2 h.1, h.2⟩

namespace LEOn

theorem nonneg (h : LEOn δ Y Z) : 0 ≤ δ := Depth.nonneg_left h.choose_spec.1

theorem exists_common (h : LEOn δ Y Z) (h' : LEOn δ V W) : ∃ η, δ ⊓ η = 0 ∧ Y ≤ η +ᵥ Z ∧ V ≤ η +ᵥ W := by
  obtain ⟨α, hα, h⟩ := h
  obtain ⟨β, hβ, h'⟩ := h'
  exact ⟨α + β, Depth.inf_add_eq_zero hα hβ, le_vadd_of_depth_le h (le_add_of_nonneg_right (Depth.nonneg_right hβ)),
    le_vadd_of_depth_le h' (le_add_of_nonneg_left (Depth.nonneg_right hα))⟩

theorem trans (h : LEOn δ X Y) (h' : LEOn δ Y Z) : LEOn δ X Z :=
  let ⟨_, disj, h, h'⟩ := h.exists_common h'; ⟨_, Depth.inf_add_eq_zero disj disj, le_vadd_trans h h'⟩

theorem mono (h : LEOn δ Y Z) (hY : Y' ≤ Y) (hZ : Z ≤ Z') : LEOn δ Y' Z' :=
  ((leOn_of_le h.nonneg hY).trans h).trans (leOn_of_le h.nonneg hZ)

theorem sup (h : LEOn δ Y Z) (h' : LEOn δ Y' Z') : LEOn δ (Y ⊔ Y') (Z ⊔ Z') :=
  let ⟨_, disj, h, h'⟩ := h.exists_common h'; ⟨_, disj, sup_le_vadd_sup h h'⟩

theorem inf (h : LEOn δ Y Z) (h' : LEOn δ Y' Z') : LEOn δ (Y ⊓ Y') (Z ⊓ Z') :=
  let ⟨_, disj, h, h'⟩ := h.exists_common h'; ⟨_, disj, inf_le_vadd_inf h h'⟩

theorem cut (h : LEOn δ Y Z) (h' : LEOn δ Y' Z') (S : E.Sub) : LEOn δ (S.cut Y Y') (S.cut Z Z') :=
  let ⟨_, disj, h, h'⟩ := h.exists_common h'; ⟨_, disj, cut_le_vadd_cut S h h'⟩

theorem tensor (h : LEOn δ Y Z) (h' : LEOn δ V W) (t : Tensor E F P) : LEOn δ (t.lat Y V) (t.lat Z W) :=
  let ⟨_, disj, h, h'⟩ := h.exists_common h'; ⟨_, Depth.inf_add_eq_zero disj disj, tensor_le_vadd_tensor t h h'⟩

theorem map (h : LEOn δ Y Z) (e : Embedding E F) : LEOn δ (e.lat Y) (e.lat Z) :=
  h.imp fun _ h => ⟨h.1, map_le_vadd_map e h.2⟩

theorem vadd_vadd (h : LEOn δ Y Z) (disj : δ ⊓ η = 0) (le : α ≤ η + β) : LEOn δ (α +ᵥ Y) (β +ᵥ Z) :=
  let ⟨_, disj', h⟩ := h; ⟨_, Depth.inf_add_eq_zero disj disj', vadd_le_vadd_vadd le h⟩

theorem vadd (h : LEOn δ Y Z) (α : Λ) : LEOn δ (α +ᵥ Y) (α +ᵥ Z) :=
  h.vadd_vadd (inf_eq_right.2 h.nonneg) (by simp)

theorem of_le_smul (h : LEOn δ Y Z) (nonneg : 0 ≤ η) (le : η ≤ a • δ) : LEOn η Y Z :=
  h.imp fun _ h' => ⟨Depth.inf_eq_zero_of_le (Depth.smul_inf_smul_eq_zero h'.1 (abs_nonneg a) zero_le_one) nonneg
    (Depth.nonneg_right h'.1) (le.trans (smul_le_smul_of_nonneg_right (le_abs_self a) h.nonneg)) (by simp), h'.2⟩

theorem depth_add (h : LEOn δ Y Z) (h' : LEOn η Y Z) : LEOn (δ + η) Y Z := by
  obtain ⟨α, hα, h⟩ := h
  obtain ⟨β, hβ, h'⟩ := h'
  refine ⟨α ⊓ β, ?_, by rw [inf_vadd]; exact le_inf h h'⟩
  have nonneg := le_inf (Depth.nonneg_right hα) (Depth.nonneg_right hβ)
  rw [inf_comm] at hα hβ ⊢
  exact Depth.inf_add_eq_zero (Depth.inf_eq_zero_of_le hα nonneg (Depth.nonneg_right hα) inf_le_left le_rfl)
    (Depth.inf_eq_zero_of_le hβ nonneg (Depth.nonneg_right hβ) inf_le_right le_rfl)

theorem depth_sum (h : ∀ i ∈ s, LEOn (d i) Y Z) : LEOn (∑ i ∈ s, d i) Y Z :=
  Finset.sum_induction d (LEOn · Y Z) (fun _ _ => depth_add) (leOn_zero Y Z) h

theorem le_of_le_vadd (h : LEOn δ Y Z) (le : Y ≤ a • δ +ᵥ Z) : Y ≤ Z :=
  let ⟨_, disj, h'⟩ := h.of_le_smul (smul_nonneg (abs_nonneg a) h.nonneg) le_rfl
  le_of_disjoint disj (le_vadd_of_depth_le le (smul_le_smul_of_nonneg_right (le_abs_self a) h.nonneg)) h'

end LEOn

theorem Within.agreeOn (h : Within η Y Z) (disj : δ ⊓ η = 0) : AgreeOn δ Y Z := ⟨⟨η, disj, h.1⟩, ⟨η, disj, h.2⟩⟩

namespace AgreeOn

theorem refl (h : 0 ≤ δ) (Y : E.Lat) : AgreeOn δ Y Y := ⟨leOn_of_le h le_rfl, leOn_of_le h le_rfl⟩

theorem symm (h : AgreeOn δ Y Z) : AgreeOn δ Z Y := ⟨h.2, h.1⟩

theorem trans (h : AgreeOn δ X Y) (h' : AgreeOn δ Y Z) : AgreeOn δ X Z := ⟨h.1.trans h'.1, h'.2.trans h.2⟩

theorem sup (h : AgreeOn δ Y Z) (h' : AgreeOn δ Y' Z') : AgreeOn δ (Y ⊔ Y') (Z ⊔ Z') := ⟨h.1.sup h'.1, h.2.sup h'.2⟩

theorem inf (h : AgreeOn δ Y Z) (h' : AgreeOn δ Y' Z') : AgreeOn δ (Y ⊓ Y') (Z ⊓ Z') := ⟨h.1.inf h'.1, h.2.inf h'.2⟩

theorem cut (h : AgreeOn δ Y Z) (h' : AgreeOn δ Y' Z') (S : E.Sub) : AgreeOn δ (S.cut Y Y') (S.cut Z Z') :=
  ⟨h.1.cut h'.1 S, h.2.cut h'.2 S⟩

theorem tensor (h : AgreeOn δ Y Z) (h' : AgreeOn δ V W) (t : Tensor E F P) : AgreeOn δ (t.lat Y V) (t.lat Z W) :=
  ⟨h.1.tensor h'.1 t, h.2.tensor h'.2 t⟩

theorem map (h : AgreeOn δ Y Z) (e : Embedding E F) : AgreeOn δ (e.lat Y) (e.lat Z) := ⟨h.1.map e, h.2.map e⟩

theorem vadd (h : AgreeOn δ Y Z) (α : Λ) : AgreeOn δ (α +ᵥ Y) (α +ᵥ Z) := ⟨h.1.vadd α, h.2.vadd α⟩

theorem vadd_vadd (h : AgreeOn δ Y Z) (disj : δ ⊓ η = 0) (le : |α - β| ≤ η) : AgreeOn δ (α +ᵥ Y) (β +ᵥ Z) :=
  (h.vadd α).trans (((Within.refl le_rfl Z).vadd le).agreeOn (by simpa using disj))

theorem of_le_smul (h : AgreeOn δ Y Z) (nonneg : 0 ≤ η) (le : η ≤ a • δ) : AgreeOn η Y Z :=
  ⟨h.1.of_le_smul nonneg le, h.2.of_le_smul nonneg le⟩

theorem depth_add (h : AgreeOn δ Y Z) (h' : AgreeOn η Y Z) : AgreeOn (δ + η) Y Z :=
  ⟨h.1.depth_add h'.1, h.2.depth_add h'.2⟩

theorem depth_sum (h : ∀ i ∈ s, AgreeOn (d i) Y Z) : AgreeOn (∑ i ∈ s, d i) Y Z :=
  ⟨.depth_sum fun i hi => (h i hi).1, .depth_sum fun i hi => (h i hi).2⟩

end AgreeOn

structure SupportedOn (Y : E.Lat) (δ : Λ) : Prop where
  nonneg : 0 ≤ δ
  exists_boundedBy : ∃ a : ℝ, Y.BoundedBy (a • δ)

theorem BoundedBy.supportedOn (h : Y.BoundedBy δ) : Y.SupportedOn δ := ⟨h.nonneg, 1, by simpa⟩

theorem BoundedBy.supportedOn_of_smul (h : Y.BoundedBy (a • δ)) (nonneg : 0 ≤ δ) : Y.SupportedOn δ := ⟨nonneg, a, h⟩

theorem supportedOn_o (h : 0 ≤ δ) : E.o.SupportedOn δ := (boundedBy_o h).supportedOn

namespace SupportedOn

theorem eventually (h : Y.SupportedOn δ) : ∀ᶠ a : ℝ in Filter.atTop, Y.BoundedBy (a • δ) :=
  let ⟨a, bdd⟩ := h.2; (Filter.eventually_ge_atTop a).mono fun _ le => bdd.mono (smul_le_smul_of_nonneg_right le h.1)

theorem exists_common (h : Y.SupportedOn δ) (h' : V.SupportedOn δ) :
    ∃ a : ℝ, 0 ≤ a ∧ Y.BoundedBy (a • δ) ∧ V.BoundedBy (a • δ) :=
  ((Filter.eventually_ge_atTop 0).and (h.eventually.and h'.eventually)).exists

theorem of_le_smul (h : Y.SupportedOn δ) (nonneg : 0 ≤ η) (le : δ ≤ a • η) : Y.SupportedOn η :=
  let ⟨b, hb, bdd, _⟩ := h.exists_common h
  ⟨nonneg, b * a, bdd.mono (by rw [mul_smul]; exact smul_le_smul_of_nonneg_left le hb)⟩

theorem mono (h : Y.SupportedOn δ) (le : δ ≤ η) : Y.SupportedOn η := h.of_le_smul (a := 1) (h.1.trans le) (by simpa)

theorem sup (h : Y.SupportedOn δ) (h' : Z.SupportedOn δ) : (Y ⊔ Z).SupportedOn δ :=
  let ⟨a, _, y, z⟩ := h.exists_common h'; ⟨h.1, a, y.sup z⟩

theorem inf (h : Y.SupportedOn δ) (h' : Z.SupportedOn δ) : (Y ⊓ Z).SupportedOn δ :=
  let ⟨a, _, y, z⟩ := h.exists_common h'; ⟨h.1, a, y.inf z⟩

theorem cut (h : Y.SupportedOn δ) (h' : Z.SupportedOn δ) (S : E.Sub) : (S.cut Y Z).SupportedOn δ :=
  let ⟨a, _, y, z⟩ := h.exists_common h'; ⟨h.1, a, S.boundedBy_cut y z⟩

theorem tensor (h : Y.SupportedOn δ) (h' : V.SupportedOn δ) (t : Tensor E F P) : (t.lat Y V).SupportedOn δ := by
  obtain ⟨a, _, y, z⟩ := h.exists_common h'
  refine ⟨h.1, a + a, ?_⟩
  rw [add_smul]
  exact (t.lat_o ▸ y.within.tensor z.within t).boundedBy (add_nonneg y.nonneg y.nonneg)

theorem map (h : Y.SupportedOn δ) (e : Embedding E F) : (e.lat Y).SupportedOn δ :=
  ⟨h.1, h.2.imp fun _ y => (e.lat_o ▸ y.within.map e).boundedBy y.nonneg⟩

theorem vadd (h : Y.SupportedOn δ) (le : |η| ≤ a • δ) : (η +ᵥ Y).SupportedOn δ :=
  let ⟨b, y⟩ := h.2; ⟨h.1, a + b, (y.vadd η).mono (by rw [add_smul]; gcongr)⟩

theorem smul_vadd (h : Y.SupportedOn δ) (a : ℝ) : (a • δ +ᵥ Y).SupportedOn δ :=
  h.vadd (a := |a|) (by rw [Depth.abs_smul, abs_of_nonneg h.1])

theorem agreeOn_o (h : Y.SupportedOn δ) (disj : η ⊓ δ = 0) : AgreeOn η Y E.o :=
  let ⟨_, ha, y, _⟩ := h.exists_common h
  y.within.agreeOn (by simpa using Depth.smul_inf_smul_eq_zero disj zero_le_one ha)

end SupportedOn

theorem LEOn.le (h : LEOn δ Y Z) (hY : Y.SupportedOn δ) (hZ : Z.SupportedOn δ) : Y ≤ Z :=
  let ⟨a, _, y, z⟩ := hY.exists_common hZ; h.le_of_le_vadd (a := a + a) (add_smul a a δ ▸ y.le_vadd z)

theorem AgreeOn.eq (h : AgreeOn δ Y Z) (hY : Y.SupportedOn δ) (hZ : Z.SupportedOn δ) : Y = Z :=
  le_antisymm (h.1.le hY hZ) (h.2.le hZ hY)

def clamp (δ : Λ) (Y : E.Lat) : E.Lat := Y ⊓ (δ +ᵥ E.o) ⊔ (-δ +ᵥ E.o)

theorem boundedBy_clamp (h : 0 ≤ δ) (Y : E.Lat) : (Y.clamp δ).BoundedBy δ :=
  ⟨h, le_sup_right, sup_le inf_le_right ((neg_vadd_le h _).trans (le_vadd h _))⟩

theorem BoundedBy.clamp_eq (h : Y.BoundedBy δ) : Y.clamp δ = Y := by
  rw [clamp, inf_eq_left.2 h.le, sup_eq_left.2 h.ge]

theorem within_clamp (le : |α - β| ≤ η) (Y : E.Lat) : Within η (Y.clamp α) (Y.clamp β) := by
  have twist {α β : Λ} (le : |α - β| ≤ η) : Within η (α +ᵥ E.o) (β +ᵥ E.o) := by
    simpa using (Within.refl le_rfl E.o).vadd le
  exact ((Within.refl ((abs_nonneg _).trans le) Y).inf (twist le)).sup (twist (by rwa [neg_sub_neg, abs_sub_comm]))

theorem BoundedBy.agreeOn_clamp (h : Y.BoundedBy (δ + η)) (disj : δ ⊓ η = 0) : AgreeOn δ Y (Y.clamp δ) := by
  have := within_clamp (α := δ + η) (β := δ) (η := η) (by simp [abs_of_nonneg (Depth.nonneg_right disj)]) Y
  rw [h.clamp_eq] at this
  exact this.agreeOn disj

end FontaineMazurTheory.Bundle.Lat

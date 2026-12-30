import Gln.GaussianModel.RankTwo.Heights.Sections.LatticePreservingMaps
import Gln.GaussianModel.RankTwo.Foundations.LatticeBases.LatticeBasis
import Gln.GaussianModel.MaassForms.RichFields.Cancellation

noncomputable section
namespace RankTwoForms.Heights.Sections
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {T U V : Set Site} {Z A : K.Sub Unit} {I X Y : K.Mod Unit} (c : Cancel T Z ⊤)

def lower (Y : K.Mod Unit) : K.Mod Unit := (sub c.ψ.graph).relPreimage ((Y ⊔ sub Z).pow _)

omit [ValuedField K] in
theorem down_eq (A : K.Sub Unit) : c.down A = c.ψ.graph.relPreimage ((A ⊔ Z).pow _) := by ext; simp [c.mem_down]

theorem lower_eq (Y) : lower c Y = (sub.onMap c.ψ).preimage ((Y ⊔ sub Z).pow _) := by simp [lower, Lin.Map.preimage]

@[gcongr] theorem lower_mono (l : X ≤ Y) : lower c X ≤ lower c Y := by unfold lower; gcongr
@[gcongr] theorem lower_within (l : X ≲ Y) : lower c X ≲ lower c Y := Within.relPreimage .rfl (l.sup_sup .rfl).pow
@[simp] theorem lower_sub (A) : lower c (sub A) = sub (c.down A) := by simp [lower, down_eq, -Hom.map_graph]
@[simp] theorem span_lower (Y) : span (lower c Y) = c.down (span Y) := by simp [lower, down_eq, -Hom.map_graph]
@[simp] theorem core_lower (Y) : core (lower c Y) = c.down (core Y) := by simp [lower, down_eq, -Hom.map_graph]
@[simp] theorem lower_twist (t Y) : lower c (twist t Y) = twist t (lower c Y) := by simp [lower, -Hom.map_graph]
@[simp] theorem lower_sup_kernel (Y) : lower c (Y ⊔ sub Z) = lower c Y := by simp [lower]

theorem lies_lower (y : Lies U Y) : Lies (U ∪ (T ∪ c.new)) (lower c Y) := by unfold lower; sites [c.on_ψ, c.on_bot]

theorem lower_inf (l : sub Z ≤ Y) (X) : lower c (X ⊓ Y) = lower c X ⊓ lower c Y := by
  simp only [lower_eq, ← Lin.Map.preimage_inf, ← pow_inf, inf_comm _ Y, sup_of_le_left l, inf_sup_assoc_of_le _ l]

theorem preimage_kernel : (sub.onMap c.ψ).preimage ((sub Z).pow _) = ⊥ := by simpa [lower_eq] using lower_sub c ⊥

theorem preimage_image_sup (Y : K.Mod Unit) : (sub.onMap c.ψ).preimage ((sub.onMap c.ψ).image Y ⊔ (sub Z).pow _) = Y := by
  refine le_antisymm (fun x m => ?_) (Lin.Map.image_le_iff.1 le_sup_left)
  obtain ⟨_, a, z, b, e⟩ := mem_sup.1 (Lin.Map.mem_preimage.1 m)
  obtain ⟨y, a, rfl⟩ := Lin.Map.mem_image.1 a
  have : x - y ∈ (sub.onMap c.ψ).preimage ((sub Z).pow _) := Lin.Map.mem_preimage.2 (by rwa [_root_.map_sub, ← e, add_sub_cancel_left])
  rw [preimage_kernel, mem_bot, sub_eq_zero] at this
  rwa [this]

theorem image_lower (y : Lies c.newᶜ Y) : (sub.onMap c.ψ).image (lower c Y) ⊔ (sub Z).pow _ = (lat c.Q * (Y ⊔ sub Z) ⊔ sub Z).pow _ := by
  have r : (sub.onMap c.ψ).range ⊔ (sub Z).pow _ = (sub c.Q ⊔ sub Z).pow _ := by simpa [sup_comm] using congr(sub $c.range)
  rw [lower_eq, Lin.Map.image_preimage, inf_comm, inf_sup_assoc_of_le _ (pow_mono le_sup_right), r, ← pow_inf, ← inf_sup_assoc_of_le _ le_sup_right,
    lat_mul (by sites [c.on_Q, c.on_bot, c.disjoint]), inf_comm]

theorem lower_sup (x : Lies c.newᶜ X := by sites) (y : Lies c.newᶜ Y := by sites) : lower c (X ⊔ Y) = lower c X ⊔ lower c Y := by
  have := c.on_Q; have := c.on_bot; have := c.disjoint
  rw [← preimage_image_sup c (lower c X ⊔ _), Lin.Map.image_sup, sup_sup_distrib_right, image_lower c x, image_lower c y, ← pow_sup, ← sup_sup_distrib_right,
    ← mul_sup_eq, ← sup_sup_distrib_right, ← image_lower c (by sites), preimage_image_sup]

theorem len_lower (w : X ≲ Y ⊔ sub Z := by within) (x : Lies c.newᶜ X := by sites) (y : Lies c.newᶜ Y := by sites) :
    len (lower c X) (lower c Y) = len X (Y ⊔ sub Z) / (1 - rk Z) := by
  have := c.on_Q; have := c.on_bot; have := c.disjoint
  have v : lower c X ≲ lower c Y := by simpa using lower_within c w
  have i : (sub.onMap c.ψ).image (lower c X) ≲ (sub.onMap c.ψ).image (lower c Y) := Within.relImage .rfl v
  have e : len (lower c X) (lower c Y) = len ((sub.onMap c.ψ).image (lower c X) ⊔ (sub Z).pow _) ((sub.onMap c.ψ).image (lower c Y) ⊔ (sub Z).pow _) := by
    refine le_antisymm ?_ ((len_sup_right _ _ _ i).trans (len_relImage_le _ _ _ v))
    conv_lhs => rw [← preimage_image_sup c (lower c X), ← preimage_image_sup c (lower c Y)]
    exact len_relPreimage_le _ _ _ (i.sup_sup .rfl)
  have m : lat c.Q * (X ⊔ sub Z) ≲ lat c.Q * (Y ⊔ sub Z) := Within.mul .rfl (by within)
  rw [e, image_lower c x, image_lower c y, len_pow _ _, len_sup_of_le le_sup_right, len_congr_right (Z := lat c.Q * (Y ⊔ sub Z)), len_mul_right _ _ _,
    len_sup_of_le le_sup_right, eq_div_iff (by simpa using c.pos.ne'), fibreRank_lat, Nat.card_fin]
  · linear_combination len X (Y ⊔ sub Z) * (by simpa using c.scale : c.n * rk c.Q * (1 - rk Z) = 1)
  · rw [lat_mul, lat_mul]; apply le_antisymm <;> order

theorem lower_mul (i : Lies (T ∪ c.new)ᶜ I := by sites) (a : Apart I Y := by sites) : lower c (I * Y) = I * lower c Y := by
  have := c.on_ψ; have := c.on_bot
  have l : I * Y ≤ sub (span I) := span_le_iff.1 (by simp)
  have p : sub (span I) ≤ (sub.onMap c.ψ).preimage ((sub (span I)).pow _) := Lin.Map.image_le_iff.1 <| by
    simpa [Lin.Map.image] using sub.mono (relImage_pow_le (Z := span I) c.ψ.graph_functional (by sites))
  conv_rhs => rw [lower, ← relImage_relSymm, ← Hom.map_relSymm, mul_eq_smul, smul_relImage (by sites) (by unfold relSymm; sites), smul_pow_eq, mul_sup_eq]
  rw [Hom.map_relSymm, relImage_relSymm, mul_sub_eq, inf_comm (span I), Hom.map_inf, ← sup_inf_assoc_of_le _ l, pow_unit, pow_inf, Hom.map_graph,
    ← Lin.Map.preimage, Lin.Map.preimage_inf, inf_assoc, inf_of_le_right p, ← lower_eq, left_eq_inf]
  exact (lower_mono c l).trans (by rw [lower_sub, c.down_off (by sites)])

section
variable {c} (h : lower c (ball 0) = ball 0)
include h

theorem lower_off (y : Lies (T ∪ c.new)ᶜ Y := by sites) : lower c Y = Y := by simpa [h, twist_zero] using lower_mul c (Y := ball 0) y

theorem lower_ball (t) : lower c (ball t) = ball t := lower_off h

theorem lower_le (l : X ≤ Y ⊔ sub Z) (y : Lies (T ∪ c.new)ᶜ Y := by sites) : lower c X ≤ Y := (lower_mono c l).trans (by rw [lower_sup_kernel, lower_off h y])

theorem len_lower_off (w : X ≲ Y ⊔ sub Z := by within) (x : Lies c.newᶜ X := by sites) (y : Lies (T ∪ c.new)ᶜ Y := by sites) :
    len (lower c X) Y = len X (Y ⊔ sub Z) / (1 - rk Z) := by rw [← len_lower c w x, lower_off h y]

theorem len_off_lower (w : X ≲ Y ⊔ sub Z := by within) (x : Lies (T ∪ c.new)ᶜ X := by sites) (y : Lies c.newᶜ Y := by sites) :
    len X (lower c Y) = len X (Y ⊔ sub Z) / (1 - rk Z) := by rw [← len_lower c w (by sites) y, lower_off h x]

end

theorem exists_integral_cancel (t : T.Countable) (z : On T Z) (r : rk Z < 1) (v : V.Countable) : ∃ c : Cancel T Z ⊤, Disjoint c.new V ∧ lower c (ball 0) = ball 0 := by
  obtain ⟨c, d⟩ := exists_cancel (E' := Z) (E := ⊤) (lt_top_iff_ne_top.2 fun e => by simp [e] at r) t z (by simp) v
  obtain ⟨b, U, u, d₁, d₂, o⟩ := exists_basis_fresh (M := lower c (ball 0)) (E := (⊤ : K.Sub Unit)) (by simp [freeRk]) (t.union c.countable) v
    (by simpa using lies_lower c (lies_ball ∅ 0)) (by simp)
  let g := Lin.Map.ofGraph b.rel b.source (by simpa using b.iso.slack)
  have := c.on_ψ; have := c.disjoint; have := c.on_Q
  refine ⟨{ c with
    ψ := c.ψ.comp g, new := c.new ∪ U, countable := c.countable.union u, disjoint := by sites, on_Q := by sites
    on_ψ := by simp only [Lin.Map.graph_comp, g, Lin.Map.graph_ofGraph, relComp, relSymm]; sites
    injective := by rw [Lin.Map.preimage_comp, c.injective]; simp [Lin.Map.preimage, g, relPreimage_bot, b.kernel]
    range := by rw [← c.range, Lin.Map.range, Lin.Map.image_comp]; congr 2; simp [Lin.Map.image, g] }, d.union_left d₂.symm, ?_⟩
  simpa [lower, Lin.Map.graph_comp, g, Basis.down] using b.down_self

end RankTwoForms.Heights.Sections

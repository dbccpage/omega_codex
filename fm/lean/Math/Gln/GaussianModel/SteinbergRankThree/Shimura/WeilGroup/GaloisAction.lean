import Gln.GaussianModel.SteinbergRankThree.Shimura.WeilGroup.SharpMapUniqueness
import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.Matrices

noncomputable section
namespace SteinbergRankThree.Weil
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Places GaussianFoundations.Motives Filter Topology
open GaussianFoundations.Ideles (Place pnorm DegOne primeClass U)
open Fields (layer exists_mem_layer layer_mono)
open Fields.NumberFieldEmbedding (eventually_factors)
variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z}
  {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]

variable (N) in
structure Maps where
  artin {F : Type} [Field F] [NumberField F] : (F →+* Qbar) → Artin Z F
  sharp {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) : (artin i).Sharp N
  index {F : Type} [Field F] [NumberField F] (i : F →+* Qbar) : (artin i).group.index = Module.finrank ℚ F
  norm {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F] {i : F →+* Qbar} {z c} (f : K →+* F) :
    (z, c) ∈ (artin i).rel → (z, classNorm f c) ∈ (artin (i.comp f)).rel

namespace Maps
variable (W : Maps N) (g h : Z) (i : F →+* Qbar)

theorem eq_of_like {i j : F →+* Qbar} (h : Like (W.artin i) (W.artin j)) : i = j := by
  obtain ⟨n, ⟨f, rfl⟩, g, rfl⟩ := ((eventually_factors i).and (eventually_factors j)).exists
  refine congrArg _ (eq_of_under_eq fun w => ?_)
  obtain ⟨z, m⟩ := (W.artin (algebraMap (layer n) Qbar)).surjective (primeClass w.1)
  obtain ⟨k, n, h⟩ := h.pow_mem (W.norm f m) (W.norm g m)
  exact eq_of_pow_mem n (norm_degOne f w) (norm_degOne g w) h

variable [HasCopies L]

include i in
theorem exists_like {B : Artin Z F} (s : B.Sharp N) : ∃ j, Like B (W.artin j) := by
  obtain ⟨n, f, -⟩ := (eventually_factors i).exists
  let e := algebraMap (layer n) Qbar
  refine (exists_like_of_usual (N := N) (B := B) (A := fun f => W.artin (e.comp f)) (T := B.group ⊓ (W.artin e).group) (B.isOpen_group.inter (Artin.isOpen_group _))
    inf_le_left (fun f z m => ((Artin.mem_group _).1 m.2).elim fun c k => (Artin.mem_group _).2 ⟨_, W.norm f k⟩) ?_).elim fun _ h => ⟨_, h⟩
  filter_upwards [s.prime one_ne_zero, (W.sharp e).prime one_ne_zero] with w s t m
  obtain ⟨⟨c, a⟩, d, b⟩ := And.imp B.mem_group.1 (Artin.mem_group _).1 m
  obtain ⟨𝔭, x⟩ := s c a
  obtain ⟨𝔓, y⟩ := t d b
  have same : pnorm 𝔓.1 = pnorm 𝔭.1 := Nat.cast_injective <| Real.log_injOn_pos (prime_pos ⟨_, 𝔓.2⟩) (prime_pos ⟨_, 𝔭.2⟩) <| by
    simpa [← B.pos_eq a, ← Artin.pos_eq _ b] using (Ideles.pos_of_U y).trans (Ideles.pos_of_U x).symm
  obtain ⟨g, k⟩ := exists_under_eq f (p := ⟨_, 𝔭.2⟩) (Maass.Legs.mem_primesAbove_of_eq same) (Maass.Legs.mem_primesAbove_of_eq (𝔭 := 𝔭.1) rfl)
  exact ⟨g, c, _, a, W.norm g b, by simpa [k] using div_mem x (mul_mem (norm_mem_units g y) (norm_degOne g 𝔓))⟩

def move : F →+* Qbar := (W.exists_like i (sharp_conjugate (W.sharp i) g)).choose

theorem like_move : Like (conjugate g (W.artin i)) (W.artin (W.move g i)) := (W.exists_like i (sharp_conjugate (W.sharp i) g)).choose_spec

theorem move_eq_iff {g} {i j : F →+* Qbar} : W.move g i = j ↔ Like (conjugate g (W.artin i)) (W.artin j) :=
  ⟨fun e => e ▸ W.like_move g i, fun h => W.eq_of_like ((W.like_move g i).symm.trans h)⟩

theorem move_eq_self {g} {i : F →+* Qbar} : W.move g i = i ↔ g ∈ (W.artin i).group := W.move_eq_iff.trans (like_conjugate_iff (W.sharp i))

theorem move_mul : W.move (g * h) i = W.move g (W.move h i) :=
  W.move_eq_iff.2 (.trans (like_of_le fun z c k => by simpa [mul_assoc] using k) (((W.like_move h i).conjugate g).trans (W.like_move g _)))

theorem move_comp (f : K →+* F) : W.move g (i.comp f) = (W.move g i).comp f := W.move_eq_iff.2 <| (W.like_move g i).imp fun _ => .imp_right fun h z =>
  let ⟨c, d, a, b, m⟩ := h z; ⟨_, _, W.norm f a, W.norm f b, by simpa using norm_mem_units f m⟩

theorem exists_move (j) : ∃ g, W.move g i = j := by
  let : SMul Z (F →+* Qbar) := ⟨fun g i => W.move g i⟩
  let : MulAction Z (F →+* Qbar) := { one_smul i := (W.move_eq_self (i := i)).2 (one_mem _), mul_smul g h i := W.move_mul g h i }
  refine (Set.eq_univ_iff_ncard (MulAction.orbit Z i) |>.2 ?_).ge (Set.mem_univ j)
  rw [← MulAction.index_stabilizer, show MulAction.stabilizer Z i = _ from Subgroup.ext fun _ => W.move_eq_self, W.index]
  simp [NumberField.Embeddings.card]

theorem move_congr {i : F →+* Qbar} {j : K →+* Qbar} {a b} (e : i a = j b) : W.move g i a = W.move g j b := by
  obtain ⟨n, ⟨f, rfl⟩, f', rfl⟩ := ((eventually_factors i).and (eventually_factors j)).exists
  rw [move_comp, move_comp]; exact congrArg (W.move g _) (Subtype.ext e : f a = f' b)

theorem exists_gal : ∃ σ : GalQ, ∀ (F : Type) [Field F] [NumberField F] (i : F →+* Qbar) (a), σ (i a) = W.move g i a := by
  choose n m using exists_mem_layer
  obtain ⟨s, e⟩ : ∃ s : Qbar → Qbar, ∀ (F : Type) [Field F] [NumberField F] (i : F →+* Qbar) (a), s (i a) = W.move g i a :=
    ⟨fun x => W.move g (algebraMap (layer (n x)) Qbar) ⟨x, m x⟩, fun _ _ _ _ _ => W.move_congr g rfl⟩
  have two (x y : Qbar) : ∃ (k : ℕ) (i : layer k →+* Qbar) (a b : _), i a = x ∧ i b = y :=
    ⟨n x ⊔ n y, algebraMap .., ⟨x, layer_mono le_sup_left (m x)⟩, ⟨y, layer_mono le_sup_right (m y)⟩, rfl, rfl⟩
  let σ : Qbar →+* Qbar := .mk' ⟨⟨s, by simpa only [map_one] using e ℚ (Rat.castHom _) 1⟩, fun x y => by
    obtain ⟨_, i, a, b, rfl, rfl⟩ := two x y; simp only [← map_mul, e]⟩ fun x y => by
    obtain ⟨_, i, a, b, rfl, rfl⟩ := two x y; show s _ = s _ + s _; simp only [← map_add, e]
  exact ⟨.ofBijective σ.toRatAlgHom (Algebra.IsAlgebraic.algHom_bijective _), e⟩

def gal : Z →* GalQ := .mk' (fun g => (W.exists_gal g).choose) fun g h => AlgEquiv.ext fun x => by
  obtain ⟨n, i, a, rfl⟩ : ∃ (n : ℕ) (i : layer n →+* Qbar) (a : _), i a = x := (exists_mem_layer x).imp fun _ m => ⟨algebraMap .., ⟨x, m⟩, rfl⟩
  rw [AlgEquiv.mul_apply, (W.exists_gal _).choose_spec, (W.exists_gal _).choose_spec, (W.exists_gal _).choose_spec, move_mul]

theorem gal_apply (a) : W.gal g (i a) = W.move g i a := (W.exists_gal g).choose_spec ..

theorem mem_group {g} {i : F →+* Qbar} : g ∈ (W.artin i).group ↔ ∀ a, W.gal g (i a) = i a := by simp only [gal_apply, ← move_eq_self, RingHom.ext_iff]

theorem continuous_gal : Continuous W.gal := continuous_of_continuousAt_one W.gal fun s m => mem_map.2 <| by
  obtain ⟨E, fin, sub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qbar s).1 (W.gal.map_one ▸ m)
  have : NumberField E := { to_finiteDimensional := fin }
  filter_upwards [(W.artin (algebraMap E Qbar)).isOpen_group.mem_nhds (one_mem _)] with g k using sub fun a => W.mem_group.1 k a

theorem surjective_gal : Function.Surjective W.gal := fun σ => by
  refine Set.image_subset_range _ _ ((Z.isCompact_ker.image W.continuous_gal).isClosed.closure_subset (mem_closure_iff_nhds.2 fun s m => ?_))
  obtain ⟨E, fin, sub⟩ := (krullTopology_mem_nhds_one_iff ℚ Qbar _).1 ((continuous_const_mul σ).tendsto' 1 σ (mul_one σ) m)
  have : NumberField E := { to_finiteDimensional := fin }
  obtain ⟨g, e⟩ := W.exists_move (algebraMap E Qbar) ((σ : Qbar →+* Qbar).comp (algebraMap E Qbar))
  refine ⟨W.gal (g * Z.real (-Z.pos g)), mul_inv_cancel_left σ (W.gal _) ▸ sub fun a => σ.symm_apply_eq.2 ((W.gal_apply _ (algebraMap E Qbar) a).trans ?_), _, by simp, rfl⟩
  rw [move_mul, W.move_eq_self.2 (RayClassTheory.real_mem (Artin.isOpen_group _) _), e]; rfl

def weil : Weil Z where
  gal := ⟨W.gal, W.continuous_gal⟩
  surjective := W.surjective_gal
  artin := W.artin
  mem_group := W.mem_group
  norm := W.norm
  conj {F _ _ i z c} g h := by
    have k : (g * z * g⁻¹, c) ∈ (conjugate g (W.artin i)).rel := by simpa [mul_assoc]
    obtain ⟨d, l⟩ := (Artin.mem_group _).1 <| (W.move_eq_self (g := g * z * g⁻¹) (i := W.move g i)).1 <| by
      rw [← move_mul, inv_mul_cancel_right, move_mul, W.move_eq_self.2 ((Artin.mem_group _).2 ⟨c, h⟩)]
    rw [(W.like_move g i).eq (sharp_conjugate (W.sharp i) g) (W.sharp _) k l]
    convert l using 3; exact RingHom.ext (W.gal_apply g i)

end Maps
end SteinbergRankThree.Weil

import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Points.Defs
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Points.Adeles
import Gln.GaussianModel.SteinbergForms.AbelianVarieties.FormalGroups.Defs

noncomputable section
namespace SteinbergForms.Abelian
open NumberField Filter Topology GaussianFoundations.Ideles

variable [Datum] {S : Finset (Place F)} {Λ Λ' Λ'' : Submodule ℤ D} {p : ℕ} {x y : Alg D (Away S)}

open Classical in
@[simps toAction col] def power (s : Set Col) : (point s).Power (Fin n) M where
  toAction := action s
  conj_mem σ := by
    have e : Set.range (action s).type = Set.range (type s) := Prod.fst_surjective.range_comp (type s)
    have k (c) : (type s c).comp (IsCMField.complexConj M : M →+* M) ∉ Set.range (type s) := fun ⟨d, h⟩ =>
      Sum.inl_ne_inr (a := d) (b := c) ((type_bijective s).1 h)
    rw [e]
    obtain ⟨c | c, rfl⟩ := (type_bijective s).2 σ
    · exact iff_of_false (k c) (not_not.2 ⟨c, rfl⟩)
    · exact iff_of_true ⟨c, by ext; simp⟩ (k c)
  coord := (AddMonoidHom.mk' (fun (a : D) (k : Ix) => embeddingQbar k.1.1 ((if k.1 ∈ s then IsCMField.complexConj M else 1) (matM a k.2 k.1.2)))
    fun _ _ => by ext; simp).toRatLinearMap
  period σ := period s (Function.invFun (type s) σ)
  emb_eq a k := by
    rw [action_type, Function.leftInverse_invFun (type_injective s)]
    by_cases m : k.1 ∈ s <;> simp [emb_point, coords_apply, m, mats_apply, flip_of_mem]
  col := Prod.snd
  existsUnique i k := ⟨(i.1, k), ⟨rfl, rfl⟩, fun _ h => Prod.ext (type_injective s h.1) h.2⟩

theorem quad_cases (σ : Quad →+* Qbar) (c) : σ = (type ∅ c).comp (algebraMap Quad M) ∨
    ComplexEmbedding.conjugate (toC.comp σ) = toC.comp ((type ∅ c).comp (algebraMap Quad M)) := by
  obtain ⟨τ, e⟩ := exists_toComplex_comp (ComplexEmbedding.lift M (toC.comp σ))
  have e (x) : toC (τ (algebraMap Quad M x)) = toC (σ x) := congr($e _).trans (ComplexEmbedding.lift_algebraMap_apply ..)
  obtain ⟨d | d, rfl⟩ := (type_bijective ∅).2 τ <;> rw [type_quad c d]
  · exact .inl (RingHom.ext fun x => toC.injective (e x).symm)
  · exact .inr (RingHom.ext fun x => star_eq_iff_star_eq.1 ((toComplex_complexConj (type ∅ d) _).symm.trans (e x)))

instance : IsTotallyComplex Quad := ⟨fun w => InfinitePlace.isComplex_iff.2 fun h => by
  obtain ⟨σ, e⟩ := exists_toComplex_comp w.embedding
  rw [← e, ComplexEmbedding.isReal_iff] at h
  obtain rfl | k := quad_cases σ (Classical.arbitrary _)
  · exact quad_ne_conj _ _ h.symm
  · exact quad_ne_conj _ _ (by rw [← k, h, h])⟩

instance : IsCMField Quad := have := IsAbelianGalois.tower_bot ℚ Quad M; .of_isAbelianGalois _

@[simps toAction col] def farPower : (point ∅).Power Ix Quad where
  toAction := (action ∅).restrict (algebraMap Quad M)
  conj_mem σ := by
    have e : toC.comp (σ.comp (IsCMField.complexConj Quad : Quad →+* Quad)) = ComplexEmbedding.conjugate (toC.comp σ) :=
      RingHom.ext (IsCMField.complexEmbedding_complexConj Quad (toC.comp σ))
    refine ⟨?_, fun h => ?_⟩
    · rintro ⟨k, h⟩ ⟨l, rfl⟩; exact quad_ne_conj k.1 l.1 ((congrArg toC.comp h).trans e)
    · obtain ⟨k⟩ : Nonempty Ix := inferInstance
      exact ⟨k, (RingHom.cancel_left toC.injective).1 (e.trans ((quad_cases σ k.1).resolve_left fun e => h ⟨k, e.symm⟩)).symm⟩
  coord := (power ∅).coord
  period _ := period ∅ (Classical.arbitrary _)
  emb_eq a k := ((power ∅).emb_eq a k).trans (congrArg (fun u : ℂˣ => u.1 * _) (period_far ..))
  col := id
  existsUnique _ k := ⟨k, ⟨type_quad .., rfl⟩, fun _ h => h.2⟩

def order : Submodule ℤ D := .span ℤ (Set.range fun k : Fin n × 𝓞 M => Cyclic.gen ^ k.1.1 * ofM (k.2 : M))

theorem gen_pow_mul (k : ℕ) (x : M) : (Cyclic.gen : D) ^ k * ofM x = ofM ((frob ^ k) x) * Cyclic.gen ^ k := (Hasse.pres D).pow_mul k x

def ofParts : (Fin n → M) ≃+ D := .ofBijective (AddMonoidHom.mk' (fun x : Fin n → M => ∑ i, (Cyclic.gen : D) ^ i.1 * ofM (x i))
  (by simp [mul_add, Finset.sum_add_distrib])) <| by
  simp only [AddMonoidHom.mk', AddMonoidHom.coe_mk, ZeroHom.coe_mk, gen_pow_mul]
  exact (Hasse.bijective_lin D).comp (.piMap fun i : Fin n => (frob ^ i.1).bijective)

theorem ofParts_apply (x) : ofParts x = ∑ i, (Cyclic.gen : D) ^ i.1 * ofM (x i) := rfl
theorem ofParts_single (i x) : ofParts (Pi.single i x) = (Cyclic.gen : D) ^ i.1 * ofM x := (Fintype.sum_eq_single i fun j h => by simp [h]).trans (by simp)
theorem ofParts_mul (x y) : ofParts x * ofM y = ofParts (y • x) := by simp [ofParts_apply, Finset.sum_mul, mul_assoc, mul_comm y]

theorem mem_order {x} : ofParts x ∈ order ↔ ∀ i, IsIntegral ℤ (x i) := by
  refine ⟨fun h i => ?_, fun h => sum_mem (t := .univ) fun i _ => Submodule.subset_span (Set.mem_range.2 ⟨(i, (⟨_, h i⟩ : 𝓞 M)), rfl⟩)⟩
  rw [← ofParts.symm_apply_apply x]; generalize ofParts x = a at h
  induction h using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨k, rfl⟩ := m
    simp only [← ofParts_single, AddEquiv.symm_apply_apply, Pi.single_apply]; split; exacts [k.2.2, isIntegral_zero]
  | zero => simpa using isIntegral_zero
  | add _ _ _ _ a b => rw [map_add]; exact a.add b
  | smul k _ _ a => rw [map_zsmul]; exact a.zsmul k

theorem nsmul_mem_order {x} {k : ℕ} : k • ofParts x ∈ order ↔ ∀ i, IsIntegral ℤ (k * x i) := by rw [← map_nsmul, mem_order]; simp

instance : order.IsLattice ℚ where
  fg := (Submodule.fg_range (ofParts.toAddMonoidHom.comp ((algebraMap (𝓞 M) M).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap).of_le <|
    fun a h => by obtain ⟨x, rfl⟩ := ofParts.surjective a; exact ⟨fun i => (⟨_, mem_order.1 h i⟩ : 𝓞 M), rfl⟩
  span_eq_top := Submodule.eq_top_iff'.2 <| ofParts.surjective.forall.2 fun x => by
    classical
    obtain ⟨k, z, h⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image x)
    rw [← Submodule.smul_mem_iff _ (Int.cast_ne_zero (α := ℚ).2 z), Int.cast_smul_eq_zsmul, ← map_zsmul]
    exact Submodule.subset_span (mem_order.2 fun i => h _ (by simp))

theorem order_frame (s) (_ : p.Prime) : (power s).Frame order p fun i => Cyclic.gen ^ i.1 := ⟨ofParts.surjective, fun x => by
  refine (Tame.mem_iff (a := ofParts x)).trans ⟨fun ⟨k, c, m⟩ i => ⟨k, c, nsmul_mem_order.1 m i⟩, fun h => ?_⟩
  choose k c m using h
  refine ⟨∏ i, k i, .prod_left fun i _ => c i, nsmul_mem_order.2 fun i => ?_⟩
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Nat.cast_mul, mul_assoc, ← nsmul_eq_mul]; exact (m i).nsmul _⟩

def Standard (p : ℕ) (Λ : Submodule ℤ D) : Prop := LeAt p order Λ ∧ LeAt p Λ order

theorem leAt_refl : LeAt p Λ Λ := fun _ m => Tame.mem_iff.2 ⟨1, by simp, by simpa⟩

theorem standard_order : Standard p order := ⟨leAt_refl, leAt_refl⟩

theorem Standard.mem_iff (h : Standard p Λ) {a} : Λ.mkQ a ∈ tame Λ p ↔ order.mkQ a ∈ tame order p := by
  have k {Λ Λ' : Submodule ℤ D} (l : LeAt p Λ Λ') (m : Λ.mkQ a ∈ tame Λ p) : Λ'.mkQ a ∈ tame Λ' p :=
    let ⟨_, c, m⟩ := Tame.mem_iff.1 m; let ⟨_, d, m⟩ := Tame.mem_iff.1 (l _ m); Tame.mem_iff.2 ⟨_, c.mul_left d, by rwa [mul_nsmul]⟩
  exact ⟨k h.2, k h.1⟩

end SteinbergForms.Abelian

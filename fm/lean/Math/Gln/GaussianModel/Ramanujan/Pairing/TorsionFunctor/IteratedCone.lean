import Gln.GaussianModel.Ramanujan.Pairing.TorsionFunctor.Depth
import Gln.GaussianModel.Ramanujan.Pairing.TorAcyclic

noncomputable section
namespace RamanujanBound.Pairing
open CategoryTheory Limits Function Submodule CochainComplex Axes

variable {G B σ : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike σ B] [AddSubgroupClass σ B] {𝒜 : G → σ} [GradedRing 𝒜]
  {R : Type} [Ring R] {k : Type} [Field k] {X : Variety k} [Algebra X.A B] {M N : GrMod 𝒜 (ModuleCat.{0} R)} {P K K₁ : GradedComplex 𝒜 R}

@[simp] theorem Tot.map_base_smul (f : M ⟶ N) (a : X.A) (t) : Tot.map f (a • t) = a • Tot.map f t := (lin X f).map_smul a t

theorem Tot.map_map {Q : GrMod 𝒜 (ModuleCat.{0} R)} (f : M ⟶ N) (g : N ⟶ Q) (t) : Tot.map g (Tot.map f t) = Tot.map (f ≫ g) t := by simp

@[simp] theorem Tot.map_neg_hom (f : M ⟶ N) : Tot.map (-f) = -Tot.map f := Tot.hom_ext (by simp)

def Multiplies (s : X.A) (u : K₁ ⟶ K) : Prop :=
  ∃ θ : ∀ n, Tot (K.X n) ≃ₗ[X.A] Tot (K₁.X n), (∀ m n t, Tot.map (K₁.d m n) (θ m t) = θ n (Tot.map (K.d m n) t)) ∧ ∀ n t, Tot.map (u.f n) (θ n t) = s • t

structure Resolution (J : Ideal X.A) (Z : Set X.Point) (η : P ⟶ K) (ρ : ∀ n, K.X n ⟶ P.X n) : Prop where
  retract (n) : η.f n ≫ ρ n = 𝟙 _
  comm (n t) : Tot.map (ρ _) (Tot.map (K.d n (n + 1)) t) - Tot.map (P.d n _) (Tot.map (ρ n) t) ∈ J • (⊤ : Submodule X.A _)
  acyclic : ∀ x ∈ Z, ∀ n t, Tot.map (ρ (n + 1)) t ∈ J • (⊤ : Submodule X.A _) → Tot.map (K.d _ (n + 1 + 1)) t = 0 →
    t ∈ within x.ideal.primeCompl (((J • ⊤ : Submodule X.A _).comap (lin X (ρ n))).map (lin X (K.d n _)))

theorem Resolution.id : Resolution (.ofList ([] : List X.A)) .univ (𝟙 P) fun _ => 𝟙 _ := ⟨by simp, by simp, by simp +contextual⟩

theorem Resolution.cone {l : List X.A} {s : X.A} {Z Z' : Set X.Point} {η : P ⟶ K} {ρ} (h : Resolution (.ofList l) Z η ρ) {u : K₁ ⟶ K} (mul : Multiplies s u)
    (reg : ∀ x ∈ Z', s ∈ x.ideal → x ∈ Z ∧ ∀ n (t : Tot (P.X n)), s • t ∈ Ideal.ofList l • (⊤ : Submodule X.A _) →
      t ∈ within x.ideal.primeCompl (Ideal.ofList l • ⊤)) :
    Resolution (.ofList (s :: l)) Z' (η ≫ mappingCone.inr u) fun n => (mappingCone.snd u).v n n (add_zero n) ≫ ρ n := by
  obtain ⟨θ, θd, θu⟩ := mul
  let pair n : Tot (K.X (n + 1)) × Tot (K.X n) →ₗ[X.A] Tot ((mappingCone u).X n) :=
    (lin X ((mappingCone.inl u).v (n + 1) n (by omega)) ∘ₗ (θ _).toLinearMap).coprod (lin X ((mappingCone.inr u).f n))
  have snd n y z : Tot.map ((mappingCone.snd u).v n n (add_zero n)) (pair n (y, z)) = z := by simp [pair, Tot.map_map, -Tot.map_comp]
  have fst n y z : Tot.map ((mappingCone.fst u).1.v n _ rfl) (pair n (y, z)) = θ _ y := by simp [pair, Tot.map_map, -Tot.map_comp]
  have onto n t : ∃ y z, pair n (y, z) = t :=
    ⟨(θ _).symm (Tot.map ((mappingCone.fst u).1.v n _ rfl) t), Tot.map ((mappingCone.snd u).v n n (add_zero n)) t,
      by simpa [pair] using congr(Tot.map $(mappingCone.id_X u n _ rfl) t)⟩
  have d n y z : Tot.map ((mappingCone u).d n (n + 1)) (pair n (y, z)) = pair _ (-Tot.map (K.d _ _) y, s • y + Tot.map (K.d _ _) z) := by
    have a := congr(Tot.map $(mappingCone.inl_v_d u (n + 1) n (n + 1 + 1) (by omega) (by omega)) (θ _ y))
    have b := congr(Tot.map $(mappingCone.inr_f_d u n (n + 1)) z)
    simp only [sub_eq_add_neg, Tot.map_add', Tot.map_neg_hom, Tot.map_comp, LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply, θd, θu] at a b
    simp [pair, a, b]; abel
  clear_value pair
  have dd n t : Tot.map (K.d (n + 1) (n + 1 + 1)) (Tot.map (K.d n _) t) = 0 := by rw [Tot.map_map, K.d_comp_d]; simp
  have mem {n} (t : Tot (P.X n)) : s • t ∈ Ideal.ofList (s :: l) • (⊤ : Submodule X.A _) := mem_cons_smul.2 ⟨t, by simp⟩
  refine ⟨by simp [h.retract], fun n t => ?_, fun x hx n t m z => ?_⟩
  · obtain ⟨y, z, rfl⟩ := onto n t
    exact mem_cons_smul.2 ⟨Tot.map (ρ _) y, by convert h.comm n z using 1; simp [d, snd]; abel⟩
  obtain ⟨y, w, rfl⟩ := onto _ t
  rw [d] at z
  have dy : Tot.map (K.d _ (n + 1 + 1 + 1)) y = 0 := by simpa [fst] using congr(Tot.map ((mappingCone.fst u).1.v _ _ rfl) $z)
  have dw : Tot.map (K.d _ _) w = -(s • y) := eq_neg_of_add_eq_zero_right (by simpa [snd] using congr(Tot.map ((mappingCone.snd u).v _ _ (add_zero _)) $z))
  by_cases o : s ∈ x.ideal
  swap
  · exact ⟨s, o, pair n (w, 0), by simp [snd], by simp [d, dw, ← map_smul (pair _)]⟩
  obtain ⟨hx, reg⟩ := reg x hx o
  obtain ⟨v, m⟩ : ∃ v, Tot.map (ρ _) (w - s • v) ∈ Ideal.ofList l • (⊤ : Submodule X.A _) :=
    let ⟨p, m⟩ := mem_cons_smul.1 m
    ⟨Tot.map (η.f _) p, by rw [map_sub, Tot.map_base_smul, Tot.map_map, h.retract]; simpa [snd] using m⟩
  obtain ⟨a, ha, my⟩ := reg _ (Tot.map (ρ _) (y + Tot.map (K.d _ _) v)) <| by
    convert neg_mem (add_mem (h.comm _ (w - s • v)) (map_mem_smul (lin X (P.d _ _)) m)) using 1; simp [dw]; abel
  obtain ⟨b, hb, y', my, e⟩ := within_of_smul ha (h.acyclic x hx _ (a • (y + Tot.map (K.d _ _) v)) (by simpa using my) (by simp [dy, dd]))
  rw [coe_lin] at e
  obtain ⟨c, hc, w', mw, e'⟩ := h.acyclic x hx n (b • (w - s • v) + s • y') (by simpa using add_mem (smul_mem _ b m) (smul_mem _ s my))
    (by simp [e, dw]; module)
  rw [coe_lin] at e'
  refine ⟨c * b, mul_mem hc hb, pair n (c • (b • v - y'), w'), mem_cons_smul.2 ⟨0, by simpa [snd] using mw⟩, ?_⟩
  rw [coe_lin, d, ← map_smul (pair _)]
  congr 1; ext <;> simp [e, e'] <;> module

variable {r : ℕ} {𝔸 : Axes 𝒜 r} [BigLength R]

theorem Resolution.exists_isIso (β : 𝔸.Base X) {J : Ideal X.A} {η : P ⟶ K} {ρ} (h : Resolution J .univ η ρ) {P' : GradedComplex 𝒜 R} (q : P ⟶ P') [Epi q]
    (ker : ∀ n t, Tot.map (q.f n) t = 0 ↔ t ∈ J • (⊤ : Submodule X.A _)) : ∃ φ : K ⟶ P', η ≫ φ = q ∧ IsIso ((𝔸.Q R).map φ) := by
  obtain ⟨φ, f⟩ : ∃ φ : K ⟶ P', ∀ n, φ.f n = ρ n ≫ q.f n := ⟨⟨fun n => ρ n ≫ q.f n, by
    rintro n _ rfl
    rw [Category.assoc, q.comm]
    exact .symm (Tot.map_ext fun t => by simpa [sub_eq_zero] using (ker _ _).2 (h.comm n t))⟩, fun _ => rfl⟩
  have e : η ≫ φ = q := by ext n : 1; simp [f, reassoc_of% h.retract]
  have := epi_of_epi_fac e
  obtain ⟨N, i, w, s⟩ : ∃ (N : GradedComplex 𝒜 R) (i : N ⟶ K) (w : _), (ShortComplex.mk i φ w).ShortExact := ⟨_, _, _, shortExact_kernel φ⟩
  have t n := s.map_of_exact (HomologicalComplex.eval _ _ n)
  have inj n : Injective (Tot.map (i.f n)) := have : Mono (i.f n) := (t n).mono_f; Tot.map_injective _
  have ex n y : Tot.map (ρ n) y ∈ J • (⊤ : Submodule X.A _) ↔ ∃ z, Tot.map (i.f n) z = y := by
    rw [← ker, Tot.map_map, ← f]; exact SetLike.ext_iff.1 (Tot.map_exact (t n).exact) y
  refine ⟨φ, e, (𝔸.isTri_Q s).isIso_right.2 (isZero_Q_iff.2 ((add_right_surjective 1).forall.2 fun n => negligible_of_torsion ?_))⟩
  refine torsion_of_irrelevant (M := N.homology (n + 1)) fun _ => β.irrelevant_of_points (0 : _ ⟶ N.X 0) (fun x y _ => ?_) (by simp)
  obtain ⟨y, rfl⟩ := Tot.map_surjective (N.homologyπ _) y
  obtain ⟨a, ha, z, m, d⟩ := h.acyclic x trivial n (Tot.map (i.f _) (Tot.map (N.iCycles _) y)) ((ex ..).2 ⟨_, rfl⟩) (by simp [Tot.map_map, -Tot.map_comp])
  obtain ⟨z, rfl⟩ := (ex ..).1 m
  have : Tot.map (N.toCycles n _) z = a • y := Tot.map_injective (N.iCycles _) (inj _ (by simpa [Tot.map_map, -Tot.map_comp] using d))
  exact ⟨a, ha, by rw [← Tot.map_base_smul, ← this, Tot.map_map, N.toCycles_comp_homologyπ]; simp⟩

end RamanujanBound.Pairing

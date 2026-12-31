import Gln.Results.AllFields.WeightFiltration.Defs
import Gln.Results.Clauses.GaloisRepresentations.PureRepresentations.Steps
import Gln.Results.Clauses.AutomorphicForms.IsobaricReciprocity.Steps

set_option autoImplicit false

noncomputable section

open Function Module

namespace MainClauses.ArithmeticGeometry.Mixed.Gr

section

variable {K A B C : Type} [Field K] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [Module K A] [Module K B] [Module K C]
  {a : End K A} {b : End K B} {c : End K C}

theorem exists_section {W : Submodule K A} {p : A →ₗ[K] B} (h : W.map p = ⊤) : ∃ s : B →ₗ[K] A, ∀ t, s t ∈ W ∧ p (s t) = t := by
  obtain ⟨s, hs⟩ := (p.domRestrict W).exists_rightInverse_of_surjective ((LinearMap.range_domRestrict _ _).trans h)
  exact ⟨W.subtype ∘ₗ s, fun t => ⟨(s t).2, LinearMap.congr_fun hs t⟩⟩

theorem det_congr (e : A ≃ₗ[K] B) (h : ∀ x, e (a x) = b (e x)) : LinearMap.det b = LinearMap.det a := by
  rw [← LinearMap.det_conj a e]
  exact congrArg _ (LinearMap.ext fun y => by simp [h])

theorem det_exact [Module.Finite K B] (i : A →ₗ[K] B) (p : B →ₗ[K] C) (inj : Injective i) (ex : Exact i p) (surj : Surjective p)
    (hi : ∀ x, i (a x) = b (i x)) (hp : ∀ x, p (b x) = c (p x)) : LinearMap.det b = LinearMap.det a * LinearMap.det c := by
  have st : LinearMap.ker p ≤ (LinearMap.ker p).comap b := fun x (hx : p x = 0) => show p (b x) = 0 by rw [hp, hx, map_zero]
  rw [LinearMap.det_eq_det_mul_det _ b st]
  congr 1
  · refine det_congr (.ofBijective (i.codRestrict (LinearMap.ker p) fun x => (ex _).2 ⟨x, rfl⟩)
      ⟨fun x y e => inj (congrArg Subtype.val e), fun y => ((ex y.1).1 y.2).imp fun x hx => Subtype.ext hx⟩) fun x => Subtype.ext (hi x)
  · refine (det_congr (p.quotKerEquivOfSurjective surj) fun x => ?_).symm
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact hp x

variable [Infinite K] [Module.Finite K A] [Module.Finite K B] [Module.Finite K C]

theorem charpoly_exact (i : A →ₗ[K] B) (p : B →ₗ[K] C) (inj : Injective i) (ex : Exact i p) (surj : Surjective p)
    (hi : ∀ x, i (a x) = b (i x)) (hp : ∀ x, p (b x) = c (p x)) : b.charpoly = a.charpoly * c.charpoly := by
  refine Polynomial.funext fun t => ?_
  rw [Polynomial.eval_mul, LinearMap.eval_charpoly, LinearMap.eval_charpoly, LinearMap.eval_charpoly]
  exact det_exact i p inj ex surj (fun x => by simp [hi]) fun x => by simp [hp]

theorem charpoly_congr (e : A ≃ₗ[K] B) (h : ∀ x, e (a x) = b (e x)) : b.charpoly = a.charpoly := by
  refine Polynomial.funext fun t => ?_
  rw [LinearMap.eval_charpoly, LinearMap.eval_charpoly]
  exact det_congr e fun x => by simp [h]

end

section

variable {G K : Type} [Field K] {A T T' : OperatorSpace G K}

theorem exists_factor (h : T.IsSubquotient A) : ∃ (p : A.V →ₗ[K] T.V) (s : T.V →ₗ[K] A.V), (∀ t, p (s t) = t) ∧
    (∀ g, T.act g = p ∘ₗ A.act g ∘ₗ s) ∧ ∀ g g' t, p (A.act g (A.act g' (s t))) = T.act g (T.act g' t) := by
  obtain ⟨W, -, p, top, -, act⟩ := h
  obtain ⟨s, hs⟩ := exists_section top
  have one (g t) : p (A.act g (s t)) = T.act g t := by rw [(act g _ (hs t).1).2, (hs t).2]
  exact ⟨p, s, fun t => (hs t).2, fun g => LinearMap.ext fun t => (one g t).symm, fun g g' t => by rw [(act g _ (act g' _ (hs t).1).1).2, one]⟩

theorem exists_map {W W' : Submodule K A.V} (h : A.IsQuotient T W W') (h' : A.IsQuotient T' W W') :
    ∃ φ : T.V →ₗ[K] T'.V, T.IsMap T' φ ∧ Surjective φ := by
  obtain ⟨p, top, ker, act⟩ := h
  obtain ⟨p', top', ker', act'⟩ := h'
  obtain ⟨s, hs⟩ := exists_section top
  have key (x) (hx : x ∈ W) : p' (s (p x)) = p' x := by
    have : s (p x) - x ∈ W ⊓ LinearMap.ker p := ⟨sub_mem (hs _).1 hx, show p _ = 0 by rw [map_sub, (hs _).2, sub_self]⟩
    rw [ker, ← ker'] at this
    exact sub_eq_zero.1 ((map_sub p' _ _).symm.trans this.2)
  refine ⟨p' ∘ₗ s, fun g t => ?_, fun t => ?_⟩
  · change p' (s (T.act g t)) = T'.act g (p' (s t))
    rw [← (act' g _ (hs t).1).2, ← key _ (act g _ (hs t).1).1, (act g _ (hs t).1).2, (hs t).2]
  · obtain ⟨x, hx, rfl⟩ : t ∈ W.map p' := top'.ge trivial
    exact ⟨p x, key x hx⟩

theorem subsingleton_of {W W' : Submodule K A.V} (h : A.IsQuotient T W W') (le : W ≤ W') : Subsingleton T.V := by
  obtain ⟨p, top, ker, -⟩ := h
  refine subsingleton_of_forall_eq 0 fun t => ?_
  obtain ⟨x, hx, rfl⟩ : t ∈ W.map p := top.ge trivial
  exact (ker.ge (le hx)).2

theorem charpoly_filtration [Infinite K] [Module.Finite K A.V] {W : ℤ → Submodule K A.V} {T : ℤ → OperatorSpace G K} [∀ w, Module.Finite K (T w).V]
    (bot : ∃ a, W a = ⊥) (top : ∃ b, W b = ⊤) (h : ∀ w, A.IsQuotient (T w) (W w) (W (w - 1))) :
    ∃ S : Finset ℤ, (∀ w ∉ S, Subsingleton (T w).V) ∧ ∀ g, (A.act g).charpoly = ∏ w ∈ S, ((T w).act g).charpoly := by
  obtain ⟨a, ha⟩ := bot
  obtain ⟨b, hb⟩ := top
  choose p top ker act using id h
  have le (w) : W (w - 1) ≤ W w := (ker w).ge.trans inf_le_left
  have mono : Monotone W := monotone_int_of_le_succ fun n => by simpa using le (n + 1)
  refine ⟨Finset.Ioc a (max a b), fun w hw => subsingleton_of (h w) ?_, fun g => ?_⟩
  · rw [Finset.mem_Ioc] at hw
    obtain l | l := le_or_gt w a
    · exact ((mono l).trans ha.le).trans bot_le
    · exact le_top.trans (hb.ge.trans (mono (by omega)))
  let χ (w : ℤ) := ((A.act g).restrict fun x hx => (act w g x hx).1).charpoly
  have step (w) : χ w = χ (w - 1) * ((T w).act g).charpoly := by
    refine charpoly_exact (Submodule.inclusion (le w)) ((p w).domRestrict _) (Submodule.inclusion_injective _) (fun x => ⟨fun hx => ?_, ?_⟩)
      (LinearMap.range_eq_top.1 ((LinearMap.range_domRestrict _ _).trans (top w))) (fun _ => rfl) fun x => (act w g x.1 x.2).2
    · exact ⟨⟨x.1, (ker w).le ⟨x.2, hx⟩⟩, rfl⟩
    · rintro ⟨y, rfl⟩
      exact ((ker w).ge y.2).2
  have all (w) (hw : a ≤ w) : χ w = ∏ w ∈ Finset.Ioc a w, ((T w).act g).charpoly := by
    induction w, hw using Int.leInduction with
    | base =>
      rw [Finset.Ioc_self, Finset.prod_empty]
      refine Polynomial.eq_one_of_monic_natDegree_zero (LinearMap.charpoly_monic _) ?_
      rw [LinearMap.charpoly_natDegree]
      exact Submodule.finrank_eq_zero.2 ha
    | succ n hn ih =>
      rw [← Finset.insert_Ioc_right_eq_Ioc_add_one hn, Finset.prod_insert (by simp), step, add_sub_cancel_right, ih, mul_comm]
  rw [← all _ (le_max_left a b)]
  exact charpoly_congr (.ofTop _ (top_unique (hb.ge.trans (mono (le_max_right a b))))) fun _ => rfl

variable [Group G]

def IsRep (A : OperatorSpace G K) : Prop := Module.Finite K A.V ∧ A.act 1 = 1 ∧ ∀ g g', A.act (g * g') = A.act g * A.act g'

theorem IsRep.sq (h : IsRep A) (sq : T.IsSubquotient A) : IsRep T := by
  obtain ⟨p, s, one, act, mul⟩ := exists_factor sq
  have := h.1
  refine ⟨.of_surjective p fun t => ⟨_, one t⟩, LinearMap.ext fun t => ?_, fun g g' => LinearMap.ext fun t => ?_⟩
  · rw [act, h.2.1]
    exact one t
  · rw [act (g * g'), h.2.2]
    exact mul g g' t

theorem IsRep.pi {n : ℕ} {C : Fin n → OperatorSpace G K} (h : ∀ a, IsRep (C a)) : IsRep (.pi C) := by
  have := fun a => (h a).1
  refine ⟨inferInstanceAs (Module.Finite K (∀ a, (C a).V)), LinearMap.ext fun x => funext fun a => ?_, fun g g' => LinearMap.ext fun x => funext fun a => ?_⟩
  · exact LinearMap.congr_fun (h a).2.1 (x a)
  · exact LinearMap.congr_fun ((h a).2.2 g g') (x a)

end

variable {G : Type} [Group G] {ℓ r n : ℕ} [Fact ℓ.Prime] {A T : OperatorSpace G ℚ_[ℓ]} {ρ : G →* GL (Fin r) (PadicAlgCl ℓ)} {τ : G →* GL (Fin n) (PadicAlgCl ℓ)}

section

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W] [Module ℚ_[ℓ] U] [Module ℚ_[ℓ] V] [Module ℚ_[ℓ] W] {m : ℕ}
  (a : Basis (Fin m) ℚ_[ℓ] U) (b : Basis (Fin n) ℚ_[ℓ] V) (c : Basis (Fin r) ℚ_[ℓ] W)

def mat : (U →ₗ[ℚ_[ℓ]] V) →+ Matrix (Fin n) (Fin m) (PadicAlgCl ℓ) where
  toFun f := (LinearMap.toMatrix a b f).map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ))
  map_zero' := by ext; simp
  map_add' f g := by ext; simp

theorem mat_comp (f : V →ₗ[ℚ_[ℓ]] W) (g : U →ₗ[ℚ_[ℓ]] V) : mat b c f * mat a b g = mat a c (f ∘ₗ g) := by
  change Matrix.map _ _ * Matrix.map _ _ = Matrix.map _ _
  rw [LinearMap.toMatrix_comp a b c, Matrix.map_mul]

theorem mat_id : mat a a .id = 1 := by
  change Matrix.map _ _ = _
  rw [LinearMap.toMatrix_id, Matrix.map_one _ (map_zero _) (map_one _)]

theorem mat_injective : Injective (mat a b) :=
  (Matrix.map_injective (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)).injective).comp (LinearMap.toMatrix a b).injective

end

theorem isRep (h : A.HasMatrix ρ) : IsRep A := by
  obtain ⟨b, hb⟩ := h
  replace hb (g) : (ρ g).val = mat b b (A.act g) := hb g
  refine ⟨.of_basis b, mat_injective b b ?_, fun g g' => mat_injective b b ?_⟩
  · rw [← hb, map_one]
    exact (mat_id b).symm
  · rw [← hb, map_mul, Units.val_mul, hb, hb]
    exact mat_comp b b b _ _

theorem IsRep.matrix (h : IsRep A) : ∃ (r : ℕ) (ρ : G →* GL (Fin r) (PadicAlgCl ℓ)), A.HasMatrix ρ := by
  have := h.1
  let b := Module.finBasis ℚ_[ℓ] A.V
  let M : G →* Matrix _ _ (PadicAlgCl ℓ) :=
    { toFun g := mat b b (A.act g)
      map_one' := by rw [h.2.1]; exact mat_id b
      map_mul' g g' := by rw [h.2.2]; exact (mat_comp b b b _ _).symm }
  exact ⟨_, M.toHomUnits, b, fun _ => rfl⟩

theorem isImage_of {E : Type} [Field E] {ρ : G →* GL (Fin r) E} {τ : G →* GL (Fin n) E} (P : Matrix (Fin n) (Fin r) E) (S : Matrix (Fin r) (Fin n) E)
    (h : ∀ g, (τ g).val = P * ((ρ g).val * S)) : PureGeometricRepresentations.IsImage τ ρ :=
  ⟨⟨⟨fun M => P * (M * S), fun M N => by rw [Matrix.add_mul, Matrix.mul_add]⟩, fun x M => by simp⟩, h⟩

theorem isImage (sq : T.IsSubquotient A) (h : A.HasMatrix ρ) (k : T.HasMatrix τ) : PureGeometricRepresentations.IsImage τ ρ := by
  obtain ⟨b, hb⟩ := h
  obtain ⟨c, hc⟩ := k
  obtain ⟨p, s, -, act, -⟩ := exists_factor sq
  refine isImage_of (mat b c p) (mat c b s) fun g => ?_
  rw [show (ρ g).val = mat b b (A.act g) from hb g, mat_comp, mat_comp, ← act]
  exact hc g

theorem exists_split {k : ℕ} {C : Fin k → OperatorSpace G ℚ_[ℓ]} {n : Fin k → ℕ} {τ : ∀ a, G →* GL (Fin (n a)) (PadicAlgCl ℓ)} (h : (OperatorSpace.pi C).HasMatrix ρ)
    (h' : ∀ a, (C a).HasMatrix (τ a)) : ∃ D : IsobaricReciprocityDirectSums.Split (PadicAlgCl ℓ) r n, D.Rep ρ τ := by
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin r) ℚ_[ℓ] (∀ a, (C a).V), ∀ g, (ρ g).val = mat b b (LinearMap.piMap fun a => (C a).act g) := h
  choose c hc using h'
  replace hc (a g) : (τ a g).val = mat (c a) (c a) ((C a).act g) := hc a g
  refine ⟨⟨fun a => mat b (c a) (.proj a), fun a => mat (c a) b (.single ℚ_[ℓ] (fun a => (C a).V) a), fun a => ?_, fun a a' ne => ?_, ?_⟩, fun g a => ?_⟩
  · rw [mat_comp, LinearMap.proj_comp_single_same, mat_id]
  · rw [mat_comp, LinearMap.proj_comp_single_ne _ _ _ _ ne, map_zero]
  · simp only [mat_comp]
    rw [← map_sum, ← mat_id b]
    exact congrArg _ (LinearMap.ext fun x => by simp [Finset.univ_sum_single])
  · simp only [hb, hc, mat_comp]
    refine ⟨rfl, congrArg _ (LinearMap.ext fun x => funext fun a' => ?_)⟩
    obtain rfl | ne := eq_or_ne a' a
    · simp
    · simp [Pi.single_eq_of_ne ne]

theorem charpoly_eq (h : A.HasMatrix ρ) [Module.Finite ℚ_[ℓ] A.V] (g) : (ρ g).val.charpoly = (A.act g).charpoly.map (algebraMap ℚ_[ℓ] (PadicAlgCl ℓ)) := by
  obtain ⟨b, hb⟩ := h
  rw [hb, Matrix.charpoly_map, LinearMap.charpoly_toMatrix]

theorem charpoly_graded {W : ℤ → Submodule ℚ_[ℓ] A.V} {T : ℤ → OperatorSpace G ℚ_[ℓ]} {n : ℤ → ℕ} {τ : ∀ w, G →* GL (Fin (n w)) (PadicAlgCl ℓ)}
    (bot : ∃ a, W a = ⊥) (top : ∃ b, W b = ⊤) (q : ∀ w, A.IsQuotient (T w) (W w) (W (w - 1))) (h : A.HasMatrix ρ) (k : ∀ w, (T w).HasMatrix (τ w)) :
    ∃ S : Finset ℤ, (∀ w, w ∈ S ↔ n w ≠ 0) ∧ ∀ g, (ρ g).val.charpoly = ∏ w ∈ S, (τ w g).val.charpoly := by
  have := (isRep h).1
  have := fun w => (isRep (k w)).1
  obtain ⟨S, out, eq⟩ := charpoly_filtration bot top q
  refine ⟨S.filter (n · ≠ 0), fun w => Finset.mem_filter.trans (and_iff_right_of_imp fun ne => by_contra fun hw => ?_), fun g => ?_⟩
  · obtain ⟨c, -⟩ := k w
    have := out w hw
    exact c.ne_zero ⟨0, Nat.pos_of_ne_zero ne⟩ (Subsingleton.elim _ _)
  · rw [Finset.prod_filter_of_ne, charpoly_eq h, eq, Polynomial.map_prod]
    · exact Finset.prod_congr rfl fun w _ => (charpoly_eq (k w) g).symm
    · refine fun w _ ne e => ne (Polynomial.eq_one_of_monic_natDegree_zero (Matrix.charpoly_monic _) ?_)
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, e]

end MainClauses.ArithmeticGeometry.Mixed.Gr

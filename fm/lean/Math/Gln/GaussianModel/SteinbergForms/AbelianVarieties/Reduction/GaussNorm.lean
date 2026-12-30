import Gln.GaussianModel.SteinbergForms.AbelianVarieties.Reduction.Heisenberg

noncomputable section

namespace SteinbergForms.Abelian.Reduction
open Filter

open MvPolynomial Pointwise in
theorem exists_mem_all {G k σ ρ : Type*} [AddCommGroup G] [Field k] [Finite σ] [Finite ρ] (b : G → σ → k) (X : ρ → Set G)
    (op : ∀ i a x₀, x₀ + a ∈ X i → ∃ P, eval (b x₀) P ≠ 0 ∧ ∀ x, eval (b x) P ≠ 0 → x + a ∈ X i) (dv : ∀ i, ∀ n : ℕ, 0 < n → ∃ g, n • g ∈ X i) :
    ∃ x, ∀ i, x ∈ X i := by
  classical
  let Meet (F : Set (ρ × G)) := ∀ s ⊆ F, s.Finite → ∃ x, ∀ a ∈ s, x + a.2 ∈ X a.1
  let I := ⨅ x, RingHom.ker (eval (b x))
  have fin : {F | Maximal Meet F}.Finite := by
    refine (I.finite_minimalPrimes_of_isNoetherianRing.image fun p => {a : ρ × G | ∃ P ∉ p, ∀ x, eval (b x) P ≠ 0 → x + a.2 ∈ X a.1}).subset fun F h => ?_
    obtain ⟨p, m, l⟩ : ∃ p ∈ I.minimalPrimes, ∀ a ∈ F, ∃ P ∉ p, ∀ x, eval (b x) P ≠ 0 → x + a.2 ∈ X a.1 := by
      by_contra! n
      have := I.finite_minimalPrimes_of_isNoetherianRing.to_subtype
      choose a i n using fun p : I.minimalPrimes => n p p.2
      obtain ⟨x, m⟩ := h.1 _ (Set.range_subset_iff.2 i) (Set.finite_range a)
      have := RingHom.ker_isPrime (eval (b x))
      obtain ⟨p, j, l⟩ := Ideal.exists_minimalPrimes_le (iInf_le _ x : I ≤ _)
      obtain ⟨P, z, e⟩ := op _ _ _ (m _ ⟨⟨p, j⟩, rfl⟩)
      obtain ⟨y, c, d⟩ := n ⟨p, j⟩ P fun h => z (l h)
      exact d (e y c)
    refine ⟨p, m, (h.eq_of_le (fun s u f => ?_) l).symm⟩
    obtain ⟨s, rfl⟩ := f.exists_finset_coe
    choose! P n e using u
    have := m.1.1
    obtain ⟨x, z⟩ : ∃ x, ∀ a ∈ s, eval (b x) (@P a) ≠ 0 := by
      by_contra! z
      obtain ⟨a, i, j⟩ := Ideal.IsPrime.prod_mem_iff.1 (m.1.2 (show ∏ a ∈ s, @P a ∈ I from Ideal.mem_iInf.2 fun x => by
        rw [RingHom.mem_ker, map_prod, Finset.prod_eq_zero_iff]; exact z x))
      exact n i j
    exact ⟨x, fun a i => e i x (z a i)⟩
  obtain ⟨F, l, max⟩ := Order.IsOfFiniteCharacter.exists_maximal (F := {F | Meet F}) (fun F => ⟨fun h s u _ t v => h t (v.trans u), fun h s u f => h s u f s le_rfl f⟩)
    (x := {a | a.2 ∈ X a.1}) fun s u _ => ⟨0, fun a i => by simpa using u i⟩
  let : AddAction G (ρ × G) := { vadd g a := (a.1, g + a.2), zero_vadd a := Prod.ext rfl (zero_add _), add_vadd _ _ _ := Prod.ext rfl (add_assoc ..) }
  have move (g : G) {F} (h : Meet F) : Meet (g +ᵥ F) := fun s u f => by
    obtain ⟨x, m⟩ := h (-g +ᵥ s) (Set.subset_vadd_set_iff.1 u) f.vadd_set
    exact ⟨x + -g, fun a i => add_assoc x .. ▸ m _ (Set.vadd_mem_vadd_set i)⟩
  have orb : (AddAction.orbit G F).Finite := fin.subset <| Set.range_subset_iff.2 fun g =>
    ⟨move g max.1, fun E e u => Set.subset_vadd_set_iff.2 (max.2 (move (-g) e) (Set.vadd_set_subset_iff_subset_neg_vadd_set.1 u))⟩
  have all (i) : (i, 0) ∈ F := by
    obtain ⟨g, m⟩ := dv i (AddAction.stabilizer G F).index (by rw [AddAction.index_stabilizer]; exact (Set.ncard_pos orb).2 ⟨_, AddAction.mem_orbit_self F⟩)
    rw [← Set.vadd_mem_vadd_set_iff (a := (AddAction.stabilizer G F).index • g), (AddAction.stabilizer G F).nsmul_index_mem g]
    exact l (show _ + 0 ∈ X i by simpa)
  simpa using max.1 _ (Set.range_subset_iff.2 all) (Set.finite_range _)

variable {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {A : Torus V ι} {H H' : Matrix ι ι ℂ} {Λ Λ' : Submodule ℤ V} {f g h θ : Fn ι}
  {q : ℕ} {O : ValuationSubring ℂ}

variable (A q) in
structure Good (O : Set ℂ) : Prop where
  prime : q.Prime
  inv : (q : ℂ)⁻¹ ∈ O
  span {Λ : Submodule ℤ V} [Λ.IsLattice ℚ] {H : Matrix ι ι ℂ} : A.Ample Λ H → ∃ (r : ℕ) (b : Module.Basis (Fin r) ℂ (A.theta Λ H)) (a : Fin r → powAddr q Λ),
    (∀ f i, b.repr f i = val A H f (a i)) ∧ ∀ i, ∀ x ∈ powAddr q Λ, val A H (b i) x ∈ O
  free {H : Matrix ι ι ℂ} : Pos A H → ∃ Λ : Submodule ℤ V, Λ.IsLattice ℚ ∧
    ∀ y ∈ powAddr q Λ, ∃ h ∈ A.theta Λ H, val A H h y = 1 ∧ ∀ x ∈ powAddr q Λ, val A H h x ∈ O

variable (A q O) in
@[irreducible] def nrm (H : Matrix ι ι ℂ) (f : Fn ι) : O.ValueGroup :=
  Classical.epsilon (IsGreatest (⋂ (Λ : Submodule ℤ V) (_ : Λ.IsLattice ℚ), (fun a => O.valuation (val A H f a)) '' powAddr q Λ))

variable (A q O) in
def generic : Filter V :=
  ⨅ x : {x : Matrix ι ι ℂ × Fn ι // Sec A x.1 x.2}, 𝓟 {a | O.valuation (val A x.1.1 x.1.2 a) = nrm A q O x.1.1 x.1.2}

theorem Sec.eventually (s : Sec A H f) : ∀ᶠ a in generic A q O, O.valuation (val A H f a) = nrm A q O H f := by
  unfold generic
  refine mem_iInf_of_mem (ι := {x : Matrix ι ι ℂ × Fn ι // Sec A x.1 x.2}) ⟨(H, f), s⟩ ?_
  exact mem_principal_self _

theorem val_eq_sum {r : ℕ} {b : Module.Basis (Fin r) ℂ (A.theta Λ H)} {a : Fin r → V} (e : ∀ f i, b.repr f i = val A H f (a i)) (m : f ∈ A.theta Λ H) (x) :
    val A H f x = ∑ i, val A H f (a i) * val A H (b i) x := by
  simpa [e] using (congrArg (fun g => val A H g.1 x) (b.sum_repr ⟨f, m⟩)).symm

theorem Sec.exists_ample (s : Sec A H f) (l : Λ.IsLattice ℚ) : ∃ Λ' ≤ Λ, Λ'.IsLattice ℚ ∧ A.Ample Λ' H ∧ f ∈ A.theta Λ' H := by
  obtain ⟨L, k, m⟩ := s.2
  have := isLattice_inf k l
  obtain ⟨M, le, i, a⟩ := s.1.2.exists_lattice s.1.1 (L ⊓ Λ)
  exact ⟨M, le.trans inf_le_right, i, a, Torus.theta_mono (le.trans inf_le_left) m⟩

theorem exists_le_of_mem_orbit (φ : Fn ι →ₗ[ℂ] ℂ) (m : g ∈ orbit A H Λ O f) : ∃ b ∈ Λ, O.valuation (φ g) ≤ O.valuation (φ (tr A H b f)) := by
  induction m using Submodule.span_induction with
  | mem _ h => obtain ⟨b, i, rfl⟩ := h; exact ⟨b, i, le_rfl⟩
  | zero => exact ⟨0, by simp⟩
  | add x y _ _ a b =>
    rw [map_add]
    exact (O.valuation.map_add' (φ x) (φ y)).elim (fun l => a.imp fun _ => .imp_right l.trans) fun l => b.imp fun _ => .imp_right l.trans
  | smul c x _ a =>
    rw [show c • x = c.1 • x from rfl, map_smul, smul_eq_mul, map_mul]
    exact a.imp fun _ => .imp_right (mul_le_of_le_one_left' (O.valuation_le_one c)).trans

theorem le_of_mem_orbit (φ : Fn ι →ₗ[ℂ] ℂ) {γ} (l : ∀ b ∈ Λ, O.valuation (φ (tr A H b f)) ≤ γ) (m : g ∈ orbit A H Λ O f) : O.valuation (φ g) ≤ γ :=
  let ⟨b, i, h⟩ := exists_le_of_mem_orbit φ m; h.trans (l b i)

theorem divide_le (j : ℕ) {a} (m : a ∈ divide Λ (q ^ j : ℕ)) : a ∈ powAddr q Λ := ⟨j, by rwa [mem_divide, Nat.cast_smul_eq_nsmul] at m⟩

namespace Good
variable (G : Good A q O)
include G

theorem valuation_eq : O.valuation q = 1 :=
  (O.valuation_eq_one_iff q).1 (.of_mul_eq_one ⟨_, G.inv⟩ (Subtype.ext (mul_inv_cancel₀ (by simpa using G.prime.ne_zero))))

theorem isGreatest [Λ.IsLattice ℚ] (s : Sec A H f) (e : Signs A H Λ f) : IsGreatest ((fun a => O.valuation (val A H f a)) '' powAddr q Λ) (nrm A q O H f) := by
  have k {Λ : Submodule ℤ V} [l : Λ.IsLattice ℚ] (e : Signs A H Λ f) : (fun a => O.valuation (val A H f a)) '' powAddr q Λ =
      ⋂ (Λ : Submodule ℤ V) (_ : Λ.IsLattice ℚ), (fun a => O.valuation (val A H f a)) '' powAddr q Λ := by
    refine (Set.subset_iInter₂ fun L (_ : Submodule.IsLattice ℚ L) => Set.image_subset_iff.2 fun a m => ?_).antisymm (Set.iInter₂_subset Λ l)
    obtain ⟨b, i, j⟩ := exists_congruent G.prime L m
    exact ⟨b, i, by simpa using e.periodic s.1 O _ j a⟩
  rw [k e, nrm]
  refine Classical.epsilon_spec ?_
  obtain ⟨L, _, _, am, m⟩ := s.exists_ample ‹Λ.IsLattice ℚ›
  obtain ⟨r, b, a, e, int⟩ := G.span am
  obtain ⟨i, max⟩ := Finite.exists_max fun i : Option (Fin r) => O.valuation (val A H f (i.elim 0 a).1)
  rw [← k (.of m)]
  refine ⟨_, ⟨_, (i.elim 0 a).2, rfl⟩, Set.forall_mem_image.2 fun x h => ?_⟩
  rw [val_eq_sum e m]
  exact O.valuation.map_sum_le fun j _ => map_mul O.valuation .. ▸ (mul_le_of_le_one_right' (O.valuation_le_one ⟨_, int j x h⟩)).trans (max (some j))

theorem nrm_ne_zero (s : Sec A H f) (n : f ≠ 0) : nrm A q O H f ≠ 0 := by
  obtain ⟨Λ, _, m⟩ := s.2
  obtain ⟨a, i, z⟩ := s.exists_ne n G.prime Λ
  exact fun e => z (by simpa [e] using (G.isGreatest s (.of m)).2 ⟨a, i, rfl⟩)

open MvPolynomial IsLocalRing in
theorem exists_all {ρ : Type} [Fintype ρ] {H : ρ → Matrix ι ι ℂ} {f : ρ → Fn ι} (s : ∀ i, Sec A (H i) (f i)) (l : Λ.IsLattice ℚ) :
    ∃ a ∈ powAddr q Λ, ∀ i, O.valuation (val A (H i) (f i) a) = nrm A q O (H i) (f i) := by
  choose L lat free using fun i => G.free (s i).1
  choose M le lat am m using fun i => (s i).exists_ample (lat i)
  obtain ⟨N, small, _, le'⟩ := exists_lattice_le .univ M lat l
  simp only [Finset.mem_univ, forall_const] at le'
  replace m (i) := Torus.theta_mono (le' i) (m i)
  have top (i) := G.isGreatest (s i) (.of (m i))
  choose r b c e int using fun i => G.span (((am i).add (am i)).mono (le' i))
  refine Exists.elim (exists_mem_all (G := powAddr q N) (fun x (j : Σ i, Fin (r i)) => residue O ⟨_, int j.1 j.2 x x.2⟩)
    (fun i => {a | O.valuation (val A (H i) (f i) a) = nrm A q O (H i) (f i)}) (fun i a y h => ?_) fun i n p => ?_) fun a h => ⟨a, powAddr_mono small a.2, h⟩
  swap
  · obtain ⟨a, j, e⟩ := (top i).1
    obtain ⟨b, j, k⟩ := exists_divide G.prime p j
    exact ⟨⟨b, j⟩, .trans (by simpa using (Signs.of (m i)).periodic (s i).1 O _ k a) e⟩
  have max (x : powAddr q N) := (top i).2 ⟨x, x.2, rfl⟩
  simp only [Set.mem_ofPred_eq] at h max ⊢
  rw [← h] at max ⊢
  generalize hz : val A (H i) (f i) ↑(y + a) = z at max ⊢
  obtain rfl | z0 := eq_or_ne z 0
  · exact ⟨1, by simp, fun x _ => by simpa using max (x + a)⟩
  obtain ⟨k, mk, one, ik⟩ := free i _ (powAddr_mono ((le' i).trans (le i)) (y + -a).2)
  replace ik (x : powAddr q N) := O.valuation_le_one ⟨_, ik _ (powAddr_mono ((le' i).trans (le i)) x.2)⟩
  obtain ⟨F, mF, vF⟩ : ∃ F ∈ A.theta N (H i + H i), ∀ x : powAddr q N,
      O.valuation z * O.valuation (val A (H i + H i) F x) = O.valuation (val A (H i) (f i) ↑(x + a)) * O.valuation (val A (H i) k ↑(x + -a)) :=
    ⟨_, Submodule.smul_mem _ z⁻¹ (square_mem (s i).1.2.1 (m i) (Torus.theta_mono ((le' i).trans (le i)) mk) a), fun x => by simp [val_mul, (s i).1.val_tr, z0]⟩
  have zp : 0 < O.valuation z := by simpa [zero_lt_iff] using z0
  have bound (x) := (vF x).trans_le (mul_le_of_le_one_right' (ik _))
  let u (x : powAddr q N) : O := ⟨_, O.mem_of_valuation_le_one _ ((mul_le_iff_le_one_right zp).1 ((bound x).trans (max _)))⟩
  obtain ⟨P, hP⟩ : ∃ P, ∀ x : powAddr q N, eval (fun j : Σ i, Fin (r i) => residue O ⟨_, int j.1 j.2 x x.2⟩) P = residue O (u x) :=
    ⟨∑ j, C (residue O (u (c i j))) * X ⟨i, j⟩, fun x => by
      simp only [map_sum, eval_mul, eval_C, eval_X]
      simp only [← map_mul, ← map_sum]
      exact congrArg _ (Subtype.ext (by simpa [u] using (val_eq_sum (e i) mF x).symm))⟩
  refine ⟨P, ?_⟩
  simp only [hP, residue_ne_zero_iff_isUnit, O.valuation_eq_one_iff]
  exact ⟨mul_left_cancel₀ zp.ne' (by rw [vF, hz, one, map_one]), fun x e => (max _).antisymm (le_trans (by rw [e, mul_one]) (bound x))⟩

theorem frequently (Λ : Submodule ℤ V) [l : Λ.IsLattice ℚ] : ∃ᶠ a in generic A q O, a ∈ powAddr q Λ :=
  (hasBasis_iInf_principal_finite _).frequently_iff.2 fun t f =>
    have := f.fintype
    let ⟨a, m, h⟩ := G.exists_all (fun i : t => i.1.2) l; ⟨a, Set.mem_iInter₂.2 fun i j => h ⟨i, j⟩, m⟩

theorem neBot : (generic A q O).NeBot := let ⟨Λ, _⟩ := exists_lattice A; frequently_true_iff_neBot _ |>.1 ((G.frequently Λ).mono (by simp))

theorem nrm_mul (s : Sec A H f) (t : Sec A H' g) : nrm A q O (H + H') (f * g) = nrm A q O H f * nrm A q O H' g := by
  have := G.neBot
  obtain ⟨a, x, y, z⟩ := (s.eventually (q := q) (O := O) |>.and (t.eventually.and (s.mul t).eventually)).exists
  rw [← x, ← y, ← z, val_mul, map_mul]

theorem nrm_pow (s : Sec A H f) {n : ℕ} (p : 0 < n) : nrm A q O (n • H) (f ^ n) = nrm A q O H f ^ n := by
  have := G.neBot
  obtain ⟨a, x, y⟩ := (s.eventually (q := q) (O := O) |>.and (s.pow p).eventually).exists
  rw [← x, ← y, val_pow, map_pow]

theorem nrm_smul (s : Sec A H f) (c : ℂ) : nrm A q O H (c • f) = O.valuation c * nrm A q O H f := by
  have := G.neBot
  obtain ⟨a, x, y⟩ := (s.eventually (q := q) (O := O) |>.and (s.smul c).eventually).exists
  simp [← x, ← y]

theorem isGreatest_tr [Λ.IsLattice ℚ] (s : Sec A H f) (e : Signs A H Λ f) (y) :
    IsGreatest ((fun a => O.valuation (val A H f (a + y))) '' powAddr q Λ) (nrm A q O H (tr A H y f)) := by
  obtain ⟨L, le, _, -, m⟩ := (s.tr y).exists_ample ‹_›
  have h := G.isGreatest (s.tr y) (.of m)
  simp only [s.1.val_tr] at h
  refine ⟨Set.image_mono (powAddr_mono le) h.1, Set.forall_mem_image.2 fun a i => h.2 ?_⟩
  obtain ⟨b, i, j⟩ := exists_congruent G.prime L i
  exact ⟨b, i, by simpa [show a + y + (b - a) = b + y by abel] using e.periodic s.1 O _ j (a + y)⟩

theorem nrm_tr_le [Λ.IsLattice ℚ] (s : Sec A H f) (t : Sec A H g) (e : Signs A H Λ f) {j : ℕ} {c : ℂ} {b}
    (m : g ∈ orbit A H (divide Λ (q ^ j : ℕ)) O (c • tr A H b f)) (y) : nrm A q O H (tr A H y g) ≤ O.valuation c * nrm A q O H (tr A H (y + b) f) := by
  obtain ⟨a, i, k⟩ := ((G.frequently Λ).and_eventually (t.tr y).eventually).exists
  rw [← k, s.1.val_tr]
  refine le_of_mem_orbit (.proj (a + y) ∘ₗ val A H) (fun x h => ?_) m
  simp only [LinearMap.comp_apply, map_smul, LinearMap.proj_apply, smul_eq_mul, map_mul, s.1.val_tr]
  gcongr
  exact (G.isGreatest_tr s e _).2 ⟨a + x, add_mem i (divide_le j h), by dsimp only; abel_nf⟩

theorem nrm_tr_tr (s : Sec A H f) (a b) : nrm A q O H (tr A H a (tr A H b f)) = nrm A q O H (tr A H (a + b) f) := by
  obtain ⟨c, r, e⟩ := s.1.tr_tr a b
  rw [e, G.nrm_smul (s.tr _), valuation_root O r, one_mul]

theorem exists_nrm_tr (P : IsPrincipalTheta A H Λ θ) (j : ℕ) (s : Sec A ((q ^ j) ^ 2 • H) f) (e : Signs A ((q ^ j) ^ 2 • H) Λ f) :
    ∃ γ b, ∀ y, nrm A q O ((q ^ j) ^ 2 • H) (tr A ((q ^ j) ^ 2 • H) y f) = γ * nrm A q O H (tr A H (q ^ j • (y + b)) θ) := by
  have := P.lattice
  have z : ((q ^ j : ℕ) : ℚ) ≠ 0 := by simp [G.prime.ne_zero]
  have Q := sq_smul (q ^ j) H ▸ P.dilate z
  have := Q.lattice
  obtain ⟨c, b, -, u, v⟩ := P.exists_dilate (O := O) (by simp [G.valuation_eq]) s e
  have k (y) : nrm A q O ((q ^ j) ^ 2 • H) (tr A ((q ^ j) ^ 2 • H) y (dilate (q ^ j : ℕ) θ)) = nrm A q O H (tr A H (q ^ j • y) θ) := by
    refine (G.isGreatest_tr Q.sec Q.signs y).unique ?_
    convert G.isGreatest_tr P.sec P.signs (q ^ j • y) using 1
    ext γ
    rw [Set.mem_image, Set.mem_image, iff_comm, (LinearEquiv.smulOfNeZero ℚ V _ z).surjective.exists]
    refine exists_congr fun a => and_congr (exists_congr fun i => by rw [mem_divide, smul_comm]; rfl) ?_
    rw [← sq_smul, val_dilate, smul_add, Nat.cast_smul_eq_nsmul ℚ _ y]; rfl
  refine ⟨O.valuation c, b, fun y => ?_⟩
  rw [← k]
  rw [show divide Λ ((q ^ j) ^ 2 : ℕ) = divide Λ (q ^ (j * 2) : ℕ) by rw [pow_mul]] at u v
  refine (G.nrm_tr_le Q.sec s (fun l i => Q.signs l (by rw [mem_divide, Nat.cast_smul_eq_nsmul]; exact nsmul_mem i _)) u y).antisymm ?_
  have := G.nrm_tr_le (c := 1) (b := 0) s ((Q.sec.tr b).smul c) e (by rwa [tr_zero, one_smul]) y
  rwa [map_smul, G.nrm_smul ((Q.sec.tr b).tr y), G.nrm_tr_tr Q.sec, map_one, one_mul, add_zero] at this

theorem gaussNorm_translate_eq_of_prin (P : IsPrincipalTheta A H Λ θ) (y) : nrm A q O H (tr A H y θ) = nrm A q O H θ := by
  have := P.lattice
  obtain ⟨k, hk, k0⟩ : ∃ k, (q ^ 1) ^ 2 = k + 1 ∧ k ≠ 0 := have := Nat.one_lt_pow two_ne_zero G.prime.one_lt; ⟨q ^ 2 - 1, by rw [pow_one]; omega, by omega⟩
  obtain ⟨γ, b, e⟩ := G.exists_nrm_tr P 1 (P.sec.pow (by omega)) (P.signs.pow _)
  let u (y) := nrm A q O H (tr A H y θ)
  have pos (y) : 0 < u y := zero_lt_iff.2 (G.nrm_ne_zero (P.sec.tr y) (tr_eq_zero.not.2 P.ne_zero))
  replace e (y) : u y ^ k * u y = γ * u (q ^ 1 • (y + b)) := by rw [← e, tr_pow, G.nrm_pow (P.sec.tr y) (by omega), hk, pow_succ]
  let L := Submodule.span ℤ {y, b}
  have fin : (u '' L).Finite := finite_image (Λ := Λ) (Submodule.fg_span (Set.toFinite _)) fun l i a => by
    obtain ⟨c, x, e⟩ := P.signs l i
    simp only [u]
    rw [← G.nrm_tr_tr P.sec, e, map_smul, G.nrm_smul (P.sec.tr a), valuation_sign x, one_mul]
  have st {a} (h : a ∈ L) : u (q ^ 1 • (a + b)) ∈ u '' L := ⟨_, nsmul_mem (add_mem h (Submodule.subset_span (by simp))) _, rfl⟩
  obtain ⟨_, ⟨x, i, rfl⟩, max⟩ := Set.exists_max_image _ id fin ⟨_, st (zero_mem _)⟩
  obtain ⟨_, ⟨z, j, rfl⟩, min⟩ := Set.exists_min_image _ id fin ⟨_, st (zero_mem _)⟩
  have le : u x ≤ u z := le_of_pow_le_pow_left₀ k0 zero_le <| (le_of_mul_le_mul_right ((e x).trans_le (mul_le_mul' le_rfl (max _ (st i)))) (pos x)).trans
    (le_of_mul_le_mul_right ((mul_le_mul' le_rfl (min _ (st j))).trans (e z).ge) (pos z))
  have all {a} (h : a ∈ L) : u a = u z := ((max _ ⟨a, h, rfl⟩).trans le).antisymm (min _ ⟨a, h, rfl⟩)
  simpa [u] using (all (a := y) (Submodule.subset_span (by simp))).trans (all (zero_mem _)).symm

theorem exists_square (n : ℕ) : ∃ j k, 0 < k ∧ n + k = (q ^ j) ^ 2 :=
  have := (Nat.lt_pow_self (n := n) G.prime.one_lt).trans_le (Nat.le_self_pow two_ne_zero _); ⟨n, (q ^ n) ^ 2 - n, by omega, by omega⟩

theorem nrm_tr (s : Sec A H f) (y) : nrm A q O H (tr A H y f) = nrm A q O H f := by
  obtain ⟨L, _, m⟩ := s.2
  obtain ⟨n, H, Λ, θ, rfl, le, P⟩ := s.1.exists_smul_isPrincipalTheta L
  obtain ⟨j, k, p, e⟩ := G.exists_square n
  have h := G.exists_nrm_tr (f := f * θ ^ k) P j
  rw [← e, add_nsmul] at h
  obtain ⟨γ, b, h⟩ := h (s.mul (P.sec.pow p)) ((Signs.of (Torus.theta_mono le m)).mul (P.signs.pow k))
  simp only [tr_mul, G.nrm_mul (s.tr _) ((P.sec.pow p).tr _)] at h
  simp only [tr_pow, G.nrm_pow (P.sec.tr _) p, G.gaussNorm_translate_eq_of_prin P] at h
  simpa only [tr_zero] using mul_right_cancel₀ (pow_ne_zero k (G.nrm_ne_zero P.sec P.ne_zero)) ((h y).trans (h 0).symm)

theorem le_nrm (s : Sec A H f) (a) : O.valuation (val A H f a) ≤ nrm A q O H f :=
  let ⟨_, _, m⟩ := s.2; G.nrm_tr s a ▸ (G.isGreatest_tr s (.of m) a).2 ⟨0, zero_mem _, by simp⟩

theorem nrm_le (s : Sec A H f) {γ} : nrm A q O H f ≤ γ ↔ ∀ a, O.valuation (val A H f a) ≤ γ :=
  have := G.neBot
  ⟨fun h a => (G.le_nrm s a).trans h, fun h => let ⟨a, e⟩ := (s.eventually (q := q) (O := O)).exists; e ▸ h a⟩

end Good
end SteinbergForms.Abelian.Reduction

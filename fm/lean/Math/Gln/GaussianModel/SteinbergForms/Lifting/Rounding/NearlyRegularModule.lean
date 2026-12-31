import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.SmallObstruction
import Gln.GaussianModel.SteinbergForms.Lifting.Rounding.UniversalQuotient
import Gln.GaussianModel.SteinbergForms.Lifting.Koszul.LinearResolution

noncomputable section

namespace SteinbergForms.Lifting
open CategoryTheory Limits RamanujanBound Slicing Preadditive Real

variable {D : Type*} [Category* D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {r : ℕ} {C : Type*} [Category* C] [Abelian C] [SemiLength C] {θ δ ε M : ℝ} {Z : D}

namespace poly

abbrev net (P : (poly r).Mod C) (a : ℕ) (i : Fin r) : P.obj a ⟶ P.obj (a + 1) := P.act _ _ (.X i)

end poly

namespace Sector.Line

variable {S : Sector D r} {L : S.Line C M}

section
variable {V V' W W' : C} {m : Fin r → (V ⟶ V')} {m' : Fin r → (W ⟶ W')} {u : V ⟶ W} {u' : V' ⟶ W'}

theorem Next.kills {φ : _ ⟶ Z} {ψ} (n : L.Next m' φ ψ) (e : ∀ i, m i ≫ u' = u ≫ m' i) (h : Spans m) (z : S.σ.above θ Z) (k : L.O.map u ≫ φ = 0)
    (l : -2 ≤ θ := by angles) : L.O.map u' ≫ ψ = 0 := (n.of_square e).unique (k ▸ .zero) h z

theorem Next.descend [IsTriangulated D] [Epi u] {φ : _ ⟶ Z} {ψ} (n : L.Next m φ (L.O.map u' ≫ ψ)) (e : ∀ i, m i ≫ u' = u ≫ m' i)
    (z : S.σ.above θ Z) (l : -2 ≤ θ := by angles) : ∃ φ', φ = L.O.map u ≫ φ' ∧ L.Next m' φ' ψ := by
  have k i : φ ≫ S.x i _ = L.O.map u ≫ L.O.map (m' i) ≫ ψ := by simp only [← n i, ← Functor.map_comp_assoc, e]
  obtain ⟨φ, rfl⟩ := (L.isTri u).desc φ (S.ext (L.between _).2 z fun i => by simp [k, (L.isTri u).zero_assoc])
  exact ⟨φ, rfl, fun i => L.cancel u (S.turns.above z) (by simp [← k])⟩

theorem isQuot_iff [IsTriangulated D] [Epi u] {φ : _ ⟶ Z} : IsQuot S.σ (L.O.map u ≫ φ) ↔ IsQuot S.σ φ := by
  obtain ⟨_, _, c⟩ := IsTri.cocone φ
  obtain ⟨_, _, d⟩ := IsTri.cocone (L.O.map u ≫ φ)
  exact ⟨fun ⟨h, _, _, d, b⟩ => have ⟨_, _, o, _⟩ := (L.isTri u).octahedral_cocone c d; ⟨h, _, _, c, o.isExt.below₃ (L.between _).2 b⟩,
    fun ⟨h, _, _, c, b⟩ => have ⟨_, _, o, _⟩ := (L.isTri u).octahedral_cocone c d; ⟨h, _, _, d, o.isExt.below₂ (L.between _).2.mono b⟩⟩

end

theorem exists_descend [IsTriangulated D] {W W' : ℕ → C} {m : ∀ a, Fin r → (W a ⟶ W (a + 1))} {m' : ∀ a, Fin r → (W' a ⟶ W' (a + 1))}
    (v : ∀ a, W a ⟶ W' a) [∀ a, Epi (v a)] (e : ∀ a i, m a i ≫ v _ = v _ ≫ m' a i) {a} {φ : _ ⟶ Z} {φ₁ φ₂ φ₃} (q : IsQuot S.σ φ) (n₁ : L.Next (m a) φ φ₁)
    (n₂ : L.Next (m _) φ₁ φ₂) (n₃ : L.Next (m _) φ₂ φ₃) {U} {u : U ⟶ _} (w : u ≫ v (a + 1 + 1 + 1) = 0) (z : L.O.map u ≫ φ₃ = 0)
    (small : len (W (a + 3)) ≤ rank u + len (W' (a + 3)) + δ) : ∃ (T : D) (w : Z ⟶ T) (ψ : _), φ ≫ w = L.O.map (v a) ≫ ψ ∧ IsQuot S.σ ψ ∧
      L.Long m' 3 a ψ ∧ S.σ.proj mid Z ≤ S.σ.proj mid T + M ^ 4 * δ := by
  obtain ⟨T, w, q, ⟨ψ₃, k⟩, l⟩ :=
    ((((L.obstructs w (S.turns.above (S.turns.above (S.turns.above q.1.1))) z small).untwist L).untwist L).untwist L).kill q
  obtain ⟨ψ₂, k, o₃⟩ := (k ▸ n₃.comp (S.τ.map (S.τ.map w))).descend (e _) (S.turns.above (S.turns.above q.1.1))
  obtain ⟨ψ₁, k, o₂⟩ := (k ▸ n₂.comp (S.τ.map w)).descend (e _) (S.turns.above q.1.1)
  obtain ⟨ψ, k, o₁⟩ := (k ▸ n₁.comp w).descend (e _) q.1.1
  exact ⟨T, w, ψ, k, isQuot_iff.1 (k ▸ q), ⟨_, o₁, _, o₂, _, o₃, trivial⟩, by linarith⟩

variable [Linear ℚ C]
open poly

omit [SemiLength C] in
theorem gen_net (W : C) {a} {m : Fin r →₀ ℕ} (h : m.degree = a) (i) :
    gen W a (.monomial m 1) ≫ net ((free r).obj W) a i = gen W (a + 1) (.monomial (m + .single i 1) 1) := by
  simp [net, gen_op (MvPolynomial.isHomogeneous_monomial _ h), MvPolynomial.X, add_comm]

omit [SemiLength C] in
theorem gen_monomial (W : C) {a} (m : monomials r a) : gen W a (.monomial m.1 1) = biproduct.ι (fun _ => W) m := by
  ext n; by_cases h : m = n <;> simp [gen, h, Subtype.val_inj]

theorem exists_pred {a} {m : Fin r →₀ ℕ} (h : m.degree = a + 1) {i} (p : m i ≠ 0) : ∃ n : Fin r →₀ ℕ, n.degree = a ∧ m = n + .single i 1 :=
  have ⟨n, e⟩ := exists_add_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 p))
  ⟨n, by simp [e] at h; omega, e.trans (add_comm ..)⟩

theorem exists_ne {a} {m : Fin r →₀ ℕ} (h : m.degree = a + 1) : ∃ i, m i ≠ 0 := Finsupp.ne_iff.1 (by rintro rfl; simp at h : m ≠ 0)

omit [SemiLength C] in
theorem spans_free (W : C) (a) : Spans (net ((free r).obj W) a) := fun _ f h => biproduct.hom_ext' _ _ fun m => by
  obtain ⟨i, p⟩ := exists_ne (mem_monomials.1 m.2)
  obtain ⟨n, d, e⟩ := exists_pred (mem_monomials.1 m.2) p
  rw [← gen_monomial, e, ← gen_net W d, Category.assoc, h]; simp

theorem long_free {W : C} (k) (φ : _ ⟶ Z) : L.Long (net ((free r).obj W)) k 0 φ := by
  suffices ∀ a Z (φ : _ ⟶ Z), (∀ (m n : Fin r →₀ ℕ) i j, m.degree = a → n.degree = a → m + .single i 1 = n + .single j 1 →
      L.O.map (gen W a (.monomial m 1)) ≫ φ ≫ S.x i _ = L.O.map (gen W a (.monomial n 1)) ≫ φ ≫ S.x j _) → L.Long (net ((free r).obj W)) k a φ from
    this 0 Z φ (by simp +contextual [Finsupp.degree_eq_zero_iff, Finsupp.single_left_inj])
  induction k with
  | zero => intros; trivial
  | succ k ih =>
    intro a Z φ h
    choose i p using fun m : monomials r (a + 1) => exists_ne (mem_monomials.1 m.2)
    choose n d e using fun m => exists_pred (mem_monomials.1 m.2) (p m)
    obtain ⟨ψ, eq⟩ : ∃ ψ, ∀ (m : Fin r →₀ ℕ) j, m.degree = a →
        L.O.map (gen W (a + 1) (.monomial (m + .single j 1) 1)) ≫ ψ = L.O.map (gen W a (.monomial m 1)) ≫ φ ≫ S.x j _ := by
      refine ⟨∑ m, L.O.map (biproduct.π _ m) ≫ L.O.map (gen W a (.monomial (n m) 1)) ≫ φ ≫ S.x (i m) _, fun m j k => ?_⟩
      have mem : m + .single j 1 ∈ monomials r (a + 1) := by simp [mem_monomials, k]
      rw [gen_monomial W ⟨_, mem⟩, comp_sum, Fintype.sum_eq_single ⟨_, mem⟩ fun _ ne => by rw [← L.O.map_comp_assoc, biproduct.ι_π_ne _ ne.symm]; simp,
        ← L.O.map_comp_assoc, biproduct.ι_π_self]
      simp [h _ _ _ _ k (d ⟨_, mem⟩) (e ⟨_, mem⟩)]
    refine ⟨ψ, fun j => ?_, ih _ _ _ fun m n i j dm _ e => ?_⟩
    · rw [← cancel_epi (L.O.map (𝟙 (⨁ _))), ← biproduct.total]
      simp only [Functor.map_sum, sum_comp, L.O.map_comp_assoc, ← gen_monomial]
      exact Finset.sum_congr rfl fun m _ => _ ≫= by rw [← L.O.map_comp_assoc, gen_net W (mem_monomials.1 m.2), eq _ _ (mem_monomials.1 m.2)]
    obtain rfl | ne := eq_or_ne i j; · rw [add_right_cancel e]
    obtain ⟨m, d, rfl⟩ := exists_pred dm (i := j) (by have := congr($e j); simp [ne] at this; omega)
    rw [← add_right_cancel ((add_right_comm ..).trans e), reassoc_of% eq _ _ d, reassoc_of% eq _ _ d, S.x_comm]

variable (L) in
structure Near (P : (poly r).Mod C) (z : ℂ) (δ : ℝ) {X : D} (φ : L.O.obj (P.obj 0) ⟶ X) : Prop where
  fibre : ∃ (K : D) (j : K ⟶ _), IsTri j φ ∧ S.σ.below (1 / 50) K
  kills : L.O.map (kernel.ι (biproduct.desc (net P 0))) ≫ L.times _ ≫ S.τ.map φ = 0
  desc {Z : D} (ψ : _ ⟶ Z) : S.σ.above (-2) Z → L.O.map (kernel.ι (biproduct.desc (net P 0))) ≫ L.times _ ≫ S.τ.map ψ = 0 → ∃ u, φ ≫ u = ψ
  low : S.σ.mass (S.σ.lo (-(1 / 50)) X) ≤ δ
  charge : ‖S.σ.Z X - z‖ ≤ δ

variable [IsTriangulated D] {P : (poly r).Mod C} {z : ℂ} {X : D} {φ : L.O.obj (P.obj 0) ⟶ X}

theorem Near.exists_quot_of (h : L.Near P z δ φ) (g : Spans (net P 0)) {U F : (poly r).Mod C} (u : U ⟶ (shift 1).obj F) (v : F ⟶ P) [∀ a, Epi (v.app a)]
    (w : ∀ a, u.app a ≫ v.app (1 + a) = 0) (hu : ∀ a, Spans (net U a)) (hf : Spans (net F 0)) (long : ∀ {Z} (φ : _ ⟶ Z), L.Long (net F) 3 0 φ)
    (exact : len (F.obj 3) ≤ rank (u.app 2) + len (P.obj 3) + ε) (small : M ^ 4 * ε ≤ δ) :
    ∃ (T : D) (w : X ⟶ T), IsQuot S.σ (φ ≫ w) ∧ L.Long (net P) 3 0 (φ ≫ w) ∧ S.σ.proj mid X ≤ S.σ.proj mid T + 2 * δ := by
  have sq a i := v.comm (mem_X a i)
  have := spans_iff.1 g
  obtain ⟨K, j, c, b⟩ := h.fibre
  have q : IsQuot S.σ (φ ≫ S.σ.hiπ (-(9 / 100)) X) := by
    obtain ⟨_, _, d⟩ := IsTri.cocone (φ ≫ S.σ.hiπ (-(9 / 100)) X)
    obtain ⟨_, _, o, -⟩ := c.octahedral_cocone (S.σ.isTri ..) d
    exact ⟨(c.isExt.below₃ b (L.between _).2.mono).between_hi _, _, _, d, o.isExt.below₂ b.mono (S.σ.below_lo ..).mono⟩
  obtain ⟨ψ, n⟩ := (L.isTri (biproduct.desc (net P 0))).desc _ h.kills
  obtain ⟨φ₁, n₁, φ₂, n₂, φ₃, n₃, -⟩ := long (L.O.map (v.app 0) ≫ φ ≫ S.σ.hiπ (-(9 / 100)) X)
  have z : L.O.map (u.app 0) ≫ φ₁ = 0 := by
    rw [n₁.unique (((next_iff.2 n).comp _).of_square (sq 0)) hf q.1.1, ← L.O.map_comp_assoc, w 0]; simp
  obtain ⟨T, w, ψ, e, q, n, l⟩ := exists_descend v.app sq (isQuot_iff.2 q) n₁ n₂ n₃ (w 2)
    (n₃.kills (fun i => u.comm (mem_X 1 i)) (hu 1) (S.turns.above (S.turns.above q.1.1))
      (n₂.kills (fun i => u.comm (mem_X 0 i)) (hu 0) (S.turns.above q.1.1) z)) exact
  obtain rfl : φ ≫ S.σ.hiπ _ X ≫ w = ψ := L.cancel (v.app 0) q.1.1 (by simpa using e)
  exact ⟨T, _, q, n, by linarith [S.σ.proj_additive mid (S.σ.isExt (-(9 / 100)) X), (abs_proj_le_mass S.σ mid (S.σ.lo (-(9 / 100)) X)).2, h.low,
    S.σ.monotone_mass_lo X (show -(9 / 100) ≤ -(1 / 50) by norm_num)]⟩

theorem Near.exists_quot (h : L.Near P z δ φ) (g : ∀ a, Spans (net P a)) (small : M ^ 4 * miss (syzygy.obj P) 2 ≤ δ) :
    ∃ (T : D) (w : X ⟶ T), IsQuot S.σ (φ ≫ w) ∧ L.Long (net P) 3 0 (φ ≫ w) ∧ S.σ.proj mid X ≤ S.σ.proj mid T + 2 * δ := by
  have epi a : Epi ((counit P).app a) := by
    induction a with
    | zero => exact epi_of_epi_fac ((gen_counit P (poly r).one_mem).trans (P.act_one 0))
    | succ a _ => exact epi_of_cancel_zero _ fun f e => g a f fun i => zero_of_epi_comp ((counit P).app a) <| by
                    rw [← (counit P).comm_assoc (mem_X a i), e, comp_zero]
  have sum := Degrees.Mod.len_kernel (counit P) 3
  rw [rank_of_epi] at sum
  have key {U K F : (poly r).Mod C} (u : U ⟶ (shift 1).obj K) (i : K ⟶ F) (v : F ⟶ P) (_ : Mono i) (_ : ∀ a, Epi (v.app a)) (w : i ≫ v = 0)
      (l : len (K.obj 3) = len (F.obj 3) - len (P.obj 3)) hu hf (long : ∀ Z φ, _) :=
    h.exists_quot_of (ε := len (K.obj 3) - rank (u.app 2)) (g 0) (u ≫ (shift 1).map i) v
      (fun _ => (Category.assoc ..).trans ((_ ≫= congr(($w).app _)).trans comp_zero)) hu hf (long _) <| by
        rw [show rank ((u ≫ (shift 1).map i).app 2) = _ from rank_comp_mono (u.app 2) (i.app 3)]; linarith
  exact key (counit (syzygy.obj P)) (kernel.ι (counit P)) (counit P) equalizer.ι_mono epi (kernel.condition _) sum
    (spans_free _) (spans_free _ 0) (fun _ => long_free 3) small

omit [IsTriangulated D] [Linear ℚ C] in
variable (L) in
structure Close {W : ℕ → C} (m : ∀ a, Fin r → (W a ⟶ W (a + 1))) (l : ℕ) (Q : D) (z : ℂ) (δ : ℝ) : Prop where
  charge : ‖S.σ.Z Q - z‖ ≤ δ
  low : S.σ.mass (S.σ.lo (-(1 / 25)) Q) ≤ δ
  quot : ∃ (T : D) (φ : _ ⟶ T), IsQuot S.σ φ ∧ L.Long m 3 l φ ∧ S.σ.proj mid Q ≤ S.σ.proj mid T + δ

theorem Near.tight (h : L.Near P z δ φ) (g : ∀ a, Spans (net P a)) (small : M ^ 4 * miss (syzygy.obj P) 2 ≤ δ) {Q F : D} {j : F ⟶ _}
    {p : _ ⟶ Q} (c : IsTri j p) (f : S.σ.below (1 / 10) F) (q : S.σ.above (-(1 / 10)) Q) {ψ} (n : L.Next (net P 0) p ψ)
    (high : ∀ {T} {φ : _ ⟶ T}, S.σ.above (-(9 / 100)) T → L.Long (net P) 3 0 φ → ∃ u, p ≫ u = φ) :
    L.Close (net P) 0 Q z (10 ^ 19 * δ) := by
  have pos := (norm_nonneg _).trans h.charge
  obtain ⟨T, w, t, long, l⟩ := h.exists_quot g small
  obtain ⟨v, e⟩ := high t.1.1 long
  obtain ⟨u, rfl⟩ := h.desc p q.mono (by simp [← next_iff.1 n, ← Functor.map_comp_assoc])
  obtain ⟨K, _, d, b⟩ := h.fibre
  have low {F Q V : D} {j : F ⟶ _} {u : X ⟶ Q} {k : Q ⟶ V} (c : IsTri j (φ ≫ u)) (f : S.σ.below (1 / 10) F) (c' : IsTri u k) : S.σ.below (-3) V := by
    obtain ⟨_, c'⟩ := c'.inv
    obtain ⟨_, _, o, -⟩ := d.octahedral_cocone c' c
    exact (o.isExt.below₃ b f).of_shift
  obtain ⟨V, _, c₁⟩ := IsTri.cone u
  obtain ⟨V', _, c₂⟩ := IsTri.cone (u ≫ v)
  obtain ⟨_, _, c', f'⟩ := t.2
  have b' := low (by rwa [← e, Category.assoc] at c') f' c₂
  have m := mass_lo_cone (δ := 2 * δ) c₁ c₂ q t.1.1 b'.mono (by linarith [h.low, S.σ.monotone_mass_lo X (show -(1 / 25) ≤ -(1 / 50) by norm_num)])
    (by rw [S.σ.rk_of_below b']; linarith)
  rw [S.σ.mass_iso (low c f c₁).mono.loIso] at m
  constructor
  · grw [S.σ.additive c₁.isExt, add_sub_right_comm, norm_add_le, h.charge, S.σ.norm_Z_le]; linarith
  · grw [mass_lo_ext c₁.isExt (-(1 / 50)) (-(1 / 25)), h.low, S.σ.mass_lo_le]; linarith
  · exact ⟨T, _, t, long, by linarith [S.σ.proj_additive mid c₁.isExt, (abs_proj_le_mass S.σ mid V).2]⟩

end Sector.Line
end SteinbergForms.Lifting

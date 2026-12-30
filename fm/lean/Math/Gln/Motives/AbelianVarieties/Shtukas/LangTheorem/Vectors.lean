import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Defs
import Gln.Motives.AbelianVarieties.Shtukas.LangTheorem.Subgroup
import Gln.Motives.AbelianVarieties.Shtukas.Noise.IntegralMaps

noncomputable section
set_option linter.unusedSectionVars false
namespace ShtukaTheory.Lang
open Filter Function Fibre Finset Module

variable {I : Index} {S : I → System} {φ : Fibre I S} {R M P Q κ ι : Type} [CommRing R] [Adic R] [AddCommGroup M] [Module R M]
  [AddCommGroup Q] [Module R Q] [AddCommGroup P] [Module R P] [Fintype κ] [Fintype ι] {n b : I → ℕ} {ε ν T a : ℝ}
  {Y : ∀ i, (S i).Boxes R M} {g : I → M →ₗ[R] Q} {x : κ → I → M} {y : I → M}

theorem NoRel.comp {n b : ℕ} {x : κ → M} (h : NoRel R n b x) {e : ι → κ} (inj : Injective e) : NoRel R n b fun j => x (e j) := by
  intro c lt z
  have := h (extend e c 0) (fun j => ?_) ?_
  · ext j; simpa [inj.extend_apply] using congrFun this (e j)
  · by_cases m : ∃ k, e k = j
    · obtain ⟨k, rfl⟩ := m; simpa [inj.extend_apply] using lt k
    · simp [extend_apply' _ _ _ m, Adic.L_pos]
  · rwa [← Fintype.sum_of_injective e inj (fun j => c j • x (e j)) _ (fun j m => by simp [extend_apply' _ _ _ m])
      (by simp [inj.extend_apply])]

variable (I R) in
def Dep (x : κ → I → M) (y : I → M) : Prop :=
  ∃ (d : I → ℤ) (a : ℝ) (u : κ → I → ℤ), I.IntSize d a ∧ I.Null R fun i => d i • y i + ∑ j, u j i • x j i

theorem independent_cons {k : ℕ} {x : Fin k → I → M} (h : I.Independent R x) (nd : ¬ Dep I R x y) :
    I.Independent R (Fin.cons y x : Fin (k + 1) → I → M) := by
  intro m mod z
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at z
  have m0 : ∀ᶠ i in I.𝒰, m 0 i = 0 := by_contra fun ne =>
    let ⟨a, _, s⟩ := (mod 0).exists_hasSize_int (Ultrafilter.eventually_not.2 ne); nd ⟨_, a, _, s, z⟩
  exact Fin.cases m0 (h _ (fun _ => mod _) (z.congr (m0.mono fun i e => by simp [e])))

variable [Module.Free R M] [Module.Finite R M]

theorem exists_factor (R) [CommRing R] [Adic R] [Module R M] [Module.Free R M] [Module.Finite R M] (x : κ → I → M) :
    ∃ k ≤ Fintype.card κ, ∃ f : I → (Fin k → R) →ₗ[R] M, ∀ y, Dep I R x y → ∃ z : I → Fin k → R, I.Null R fun i => y i - f i (z i) := by
  have this (i) : ∃ (f : (Fin (min (finrank R M) (Fintype.card κ)) → R) →ₗ[R] M) (π : M →ₗ[R] _), ∀ j, f (π (x j i)) = x j i := by
    obtain ⟨N, N', c, _, -, rk, m⟩ := Adic.exists_summand R (x · i)
    let e := (finBasisOfFinrankEq R N rk).equivFun
    exact ⟨N.subtype ∘ₗ e.symm.toLinearMap, e.toLinearMap ∘ₗ .fst R N N' ∘ₗ (Submodule.prodEquivOfIsCompl _ _ c).symm.toLinearMap,
      fun j => by simpa using m j⟩
  choose f π h using this
  refine ⟨_, min_le_right .., f, fun y ⟨d, a, u, s, z⟩ => ⟨fun i => π i (y i), .of_zsmul ?_ s⟩⟩
  refine (z.map fun i => .id - f i ∘ₗ π i).of_eq fun i => ?_
  simp only [map_add, map_sum, map_zsmul]
  simp [h]

variable [StateTheory] [ElementFunctorNoiseTheory] [Module.Free R Q] [Module.Finite R Q] [Module.Free R P] [Module.Finite R P]

variable (φ R) in
abbrev unitBall (a : ℝ) : AddSubgroup (φ.Hat R R) := φ.ball (fun i => (S i).β R) a

variable (φ R) in
abbrev times (y : I → M) : φ.Hat R R →+ φ.Hat R M := φ.act fun i => .toSpanSingleton R M (y i)

theorem act_times (f : I → M →ₗ[R] P) (y : I → M) (c) : φ.act f (times φ R y c) = times φ R (fun i => f i (y i)) c :=
  (act_act ..).trans (act_ext (by simp) c)

theorem times_congr {z : I → M} (h : I.Null R fun i => y i - z i) : times φ R y = times φ R z :=
  act_congr_null (.of_apply fun c => (h.smul c).of_eq (by simp [smul_sub]))

theorem times_zero (h : I.Null R y) (c) : times φ R y c = 0 := by
  rw [times_congr (z := fun _ => 0) (by simpa using h)]; simp [times]

theorem times_sum (m : κ → I → ℤ) (x : κ → I → M) (c) :
    times φ R (fun i => ∑ j, m j i • x j i) c = ∑ j, times φ R (x j) (m j • c) := by
  simp only [act_smul, ← act_zsmul, ← act_sum]
  exact act_ext (fun i r => by simp [smul_sum, smul_comm r]) c

theorem times_mem (l : φ.IsLattice Y) (v : φ.Vec Y y a) (z : ∀ᶠ i in I.𝒰, g i (y i) = 0) {c} (h : c ∈ unitBall φ R ε)
    (le : ε + a ≤ T) : times φ R y c ∈ φ.part Y g T :=
  ⟨l.mem_of_le (Bdd.mem v (isLattice_β R) l h) le,
    (act_times g y c).trans (times_zero (Index.Null.zero.congr (z.mono fun _ => Eq.symm)) c)⟩

theorem sizeLE_of_lt (hb : I.PowSize R b ε) {c : I → ℤ} (h : ∀ᶠ i in I.𝒰, |c i| < (Adic.L R : ℤ) ^ b i) :
    I.SizeLE (fun i => c i) ε := hb.sizeLE.of_le (h.mono fun _ h => mod_cast h.le)

theorem noRel_of_independent (l : φ.IsLattice Y) (h : I.Independent R x) (v : ∀ j, φ.Vec Y (x j) T) (hn : I.PowSize R n ν)
    (hb : I.PowSize R b ε) (lt : T + ε < ν) : ∀ᶠ i in I.𝒰, NoRel R (n i) (b i) fun j => x j i := by
  simp only [NoRel, ← and_imp]
  refine I.uniform_on fun c hc => ?_
  have s (j) := sizeLE_of_lt hb (hc.mono fun _ h => h.1 j)
  exact (eventually_all.2 (h (fun j i => c i j) (fun j => (s j).moderate)
    ((Vec.sum fun j _ => (v j).zsmul l (s j)).null_of_mem l hn lt (hc.mono fun _ h => h.2)))).mono fun _ => funext

theorem exists_pows (I : Index) (R) [CommRing R] [Adic R] (T : ℝ) (h : 0 ≤ ε) :
    ∃ n b ν, I.PowSize R n ν ∧ I.PowSize R b ε ∧ b ≤ n ∧ T + ε < ν := by
  obtain ⟨n, ν, hn, le, lt⟩ := I.exists_large R ((eventually_ge_atTop ε).and (eventually_gt_atTop (T + ε)))
  obtain ⟨b, le, hb⟩ := hn.exists_pow_le h le
  exact ⟨n, b, ν, hn, hb, le, lt⟩

theorem proj_mem_N (l : φ.IsLattice Y) (hn : I.Modulus n) (le : b ≤ n) (hb : I.PowSize R b ε) {c} (h : c ∈ φ.ball Y ε) :
    φ.proj n c ∈ φ.N fun i => Y i (n i) (b i) := l.balls.map_proj hn le hb ▸ ⟨c, h, rfl⟩

theorem direct_of_noRel (hn : I.PowSize R n ν) (le : b ≤ n) (hb : I.PowSize R b ε)
    (fr : ∀ᶠ i in I.𝒰, NoRel R (n i) (b i) fun j => x j i) {c : κ → φ.Hat R R} (h : ∀ j, c j ∈ unitBall φ R ε)
    (z : φ.proj n (∑ j, times φ R (x j) (c j)) = 0) (j) : c j = 0 :=
  (isLattice_β R).eq_zero hn (h j) (hb.pow_le hn le) <| congrFun (direct_mod hn.modulus le fr (fun j => φ.proj n (c j))
    (fun j => proj_mem_N (isLattice_β R) hn.modulus le hb (h j)) (by simpa only [map_sum, proj_act] using z)) j

theorem direct_of_independent (l : φ.IsLattice Y) (ind : I.Independent R x) {τ : κ → ℝ} (v : ∀ j, φ.Vec Y (x j) (τ j))
    {c : κ → φ.Hat R R} (h : ∀ j, c j ∈ unitBall φ R a) (z : ∑ j, times φ R (x j) (c j) = 0) : c = 0 := by
  obtain ⟨T, hT⟩ := Finite.exists_le τ
  obtain ⟨n, b, ν, hn, hb, le, lt⟩ := exists_pows I R T (abs_nonneg a)
  exact funext (direct_of_noRel hn le hb (noRel_of_independent l ind (fun j => (v j).mono (hT j)) hn hb lt)
    (fun j => (isLattice_β R).mem_of_le (h j) (le_abs_self a)) (by rw [z, map_zero]))

variable (φ R) in
def spanned (x : κ → I → M) (a : κ → ℝ) : AddSubgroup (φ.Hat R M) :=
  univ.sup fun j => (unitBall φ R (a j)).map (times φ R (x j))

variable {τ α : κ → ℝ}

theorem inside_spanned (l : φ.IsLattice Y) (v : ∀ j, φ.Vec Y (x j) (τ j)) (α) : φ.Inside Y (spanned φ R x α) :=
  (l.inside_finsetSup fun j _ => ((isLattice_β R).inside _).map l (v j)).1

theorem hdim_unitBall_eq (h : 0 ≤ a) : φ.hdim (unitBall φ R a) = a := by simp [(isLattice_β R).balls.hdim h]

theorem hdim_spanned_le_sum (l : φ.IsLattice Y) (v : ∀ j, φ.Vec Y (x j) (τ j)) (h : ∀ j, 0 ≤ α j) :
    φ.hdim (spanned φ R x α) ≤ ∑ j, α j :=
  (l.inside_finsetSup fun j _ => ((isLattice_β R).inside _).map l (v j)).2.trans <|
    sum_le_sum fun j _ => (((isLattice_β R).inside _).hdim_map_act_le l (v j)).trans_eq (hdim_unitBall_eq (h j))

theorem spanned_le (l : φ.IsLattice Y) (v : ∀ j, φ.Vec Y (x j) (τ j)) (z : ∀ j, ∀ᶠ i in I.𝒰, g i (x j i) = 0)
    (le : ∀ j, α j + τ j ≤ T) : spanned φ R x α ≤ φ.part Y g T :=
  Finset.sup_le fun j _ => AddSubgroup.map_le_iff_le_comap.2 fun _ h => times_mem l (v j) (z j) h (le j)

theorem sum_le_hdim_spanned (l : φ.IsLattice Y) (v : ∀ j, φ.Vec Y (x j) (τ j)) (hn : I.PowSize R n ν) (le : b ≤ n)
    (hb : I.PowSize R b ε) (fr : ∀ᶠ i in I.𝒰, NoRel R (n i) (b i) fun j => x j i) (h : ∀ j, α j ∈ Set.Icc 0 ε) :
    ∑ j, α j ≤ φ.hdim (spanned φ R x α) := by
  have β := isLattice_β (φ := φ) R
  have d (j) := (β.inside (α j)).proj n hn.modulus
  have := dim_direct d (fun c hc => direct_mod hn.modulus le fr c fun j => by
    obtain ⟨z, m, e⟩ := hc j
    exact e ▸ proj_mem_N β hn.modulus le hb (β.mem_of_le m (h j).2)) univ
  rw [sum_congr rfl fun j _ => ((β.inside (α j)).dim_proj hn (β.balls.mono ((h j).2.trans (hb.pow_le hn le)))).trans
    (hdim_unitBall_eq (h j).1)] at this
  refine this.ge.trans (le_trans ?_ ((inside_spanned l v α).dim_proj_le hn.modulus))
  refine (HasDim.Def.finsetSup fun j _ => (d j).map _).dim_mono ((inside_spanned l v α).proj n hn.modulus) (Finset.sup_le fun j m => ?_)
  exact (map_act_proj ..).ge.trans (AddSubgroup.map_mono (le_sup (f := fun j => (unitBall φ R (α j)).map (times φ R (x j))) m))

theorem hdim_spanned_eq_sum (l : φ.IsLattice Y) (v : ∀ j, φ.Vec Y (x j) (τ j)) (ind : I.Independent R x) (h : ∀ j, 0 ≤ α j) :
    φ.hdim (spanned φ R x α) = ∑ j, α j := by
  obtain ⟨T, hT⟩ := Finite.exists_le τ
  obtain ⟨a, ha⟩ := Finite.exists_le α
  obtain ⟨n, b, ν, hn, hb, le, lt⟩ := exists_pows I R T (abs_nonneg a)
  exact (hdim_spanned_le_sum l v h).antisymm (sum_le_hdim_spanned l v hn le hb
    (noRel_of_independent l ind (fun j => (v j).mono (hT j)) hn hb lt) fun j => ⟨h j, (ha j).trans (le_abs_self a)⟩)

theorem growth_mod {A B : AddSubgroup (φ.Hat R M)} {t : I → ℕ} (p : φ.Inside Y A) (q : φ.Inside Y B) (f : I → P →ₗ[R] M)
    (ht : I.PowSize R t a) (le : A ≤ φ.ball Y T) (r : ∀ w ∈ A, ∃ z, φ.hom (fun i => Res.map (t i) (f i)) z = φ.proj t w)
    (lo : ∀ z ∈ φ.ball Y (T - a), (fun i => (Adic.L R : ℤ) ^ t i) • z ∈ A → z ∈ B) :
    φ.hdim A ≤ φ.hdim B + finrank R P * a := by
  have l := p.lattice
  have sm := l.smul _ _ ht.intSize_pow.int_sizeLE
  rw [← p.dim_proj_add ht.modulus, add_comm]
  refine add_le_add (le_trans ?_ (q.hdim_map_act_le l sm)) (le_trans ?_ (l.balls.dim_range f ht.modulus le_rfl ht))
  · refine (p.inf_proj ht.modulus HasDim.def_bot).hatDimension_mono (q.map l sm) fun w m => ?_
    obtain ⟨z, hz, rfl⟩ := l.balls.div ht (le m.1) m.2
    exact ⟨z, lo z hz m.1, rfl⟩
  · refine (p.proj t ht.modulus).dim_mono ((l.state ht.modulus le_rfl).def_N.inf_range _) ?_
    rintro _ ⟨w, m, rfl⟩
    obtain ⟨u, hu, z, -, e⟩ := l.balls.divide (τ := T - a) ht.intSize_pow (l.mem_of_le (le m) (by simp))
    refine AddSubgroup.mem_inf.2 ⟨?_, r w m⟩
    rw [e, map_add, proj_pow_smul, add_zero]
    exact proj_mem_N l ht.modulus le_rfl ht hu

theorem growth {A B : AddSubgroup (φ.Hat R M)} (p : φ.Inside Y A) (q : φ.Inside Y B) (f : I → P →ₗ[R] M) (h : 0 ≤ a)
    (le : A ≤ φ.part Y g T) (r : A ≤ (φ.act f).range) (lo : φ.part Y g (T - a) ≤ B) :
    φ.hdim A ≤ φ.hdim B + finrank R P * a :=
  let ⟨_, ht⟩ := I.exists_powSize R h
  growth_mod p q f ht (le.trans inf_le_left) (fun _ m => let ⟨_, e⟩ := r m; ⟨_, e ▸ (proj_act ..).symm⟩)
    fun _ hz m => lo ⟨hz, ElementFunctorNoiseTheory.eq_zero ht.intSize_pow ((act_smul ..).symm.trans (le m).2)⟩

theorem growth_list {B : AddSubgroup (φ.Hat R M)} (q : φ.Inside Y B) (f : I → P →ₗ[R] M) (h : 0 ≤ a)
    (v : ∀ j, φ.Vec Y (x j) (T - ε)) (z : ∀ j, ∀ᶠ i in I.𝒰, g i (x j i) = 0) (hn : I.PowSize R n ν) (le : b ≤ n)
    (hb : I.PowSize R b ε) (fr : ∀ᶠ i in I.𝒰, NoRel R (n i) (b i) fun j => x j i)
    (r : ∀ j, ∃ z : I → P, I.Null R fun i => x j i - f i (z i)) (lo : φ.part Y g (T - a) ≤ B) :
    Fintype.card κ * ε ≤ φ.hdim B + finrank R P * a := by
  have l := q.lattice
  refine le_trans (by simpa using sum_le_hdim_spanned (α := fun _ => ε) l v hn le hb fr fun _ => ⟨hb.pow_nonneg, le_rfl⟩)
    (growth (inside_spanned l v fun _ => ε) q f h (spanned_le l v z (by simp)) (Finset.sup_le fun j _ => ?_) lo)
  rintro _ ⟨c, -, rfl⟩
  obtain ⟨z, e⟩ := r j
  exact ⟨times φ R z c, by rw [act_times, times_congr e]⟩

theorem card_mul_le (l : φ.IsLattice Y) (f : I → P →ₗ[R] M) (h : 0 ≤ T) (v : ∀ j, φ.Vec Y (x j) T) (hn : I.PowSize R n ν)
    (le : b ≤ n) (hb : I.PowSize R b ε) (fr : ∀ᶠ i in I.𝒰, NoRel R (n i) (b i) fun j => x j i)
    (r : ∀ j, ∃ z : I → P, I.Null R fun i => x j i - f i (z i)) (big : finrank R P * T < ε) :
    Fintype.card κ ≤ finrank R P := by
  have := growth_list (g := fun _ => (0 : M →ₗ[R] R)) (T := T + ε) l.inside_bot f (add_nonneg h hb.pow_nonneg)
    (by simpa using v) (by simp) hn le hb fr r (inf_le_left.trans (l.balls.nonpos (by simp)).le)
  rw [hdim_bot_eq_zero] at this
  by_contra! lt
  have lt : (finrank R P : ℝ) + 1 ≤ Fintype.card κ := mod_cast lt
  nlinarith [hb.pow_nonneg]

theorem exists_ker (onto : ∀ᶠ i in I.𝒰, Surjective (g i)) : ∃ k, k + finrank R Q = finrank R M ∧
    ∃ (f : I → (Fin k → R) →ₗ[R] M) (π : I → M →ₗ[R] Fin k → R), ∀ᶠ i in I.𝒰, ∀ y, g i y = 0 → f i (π i y) = y := by
  obtain ⟨k, hk, e, he⟩ := exists_splits onto
  refine ⟨k, hk, fun i => (e i).toLinearMap ∘ₗ .inl R _ _, fun i => .fst R _ _ ∘ₗ (e i).symm.toLinearMap,
    he.mono fun i h => (e i).surjective.forall.2 fun z k => ?_⟩
  rw [h] at k
  simp [← k]

theorem card_le_rank (l : φ.IsLattice Y) (onto : ∀ᶠ i in I.𝒰, Surjective (g i)) (ind : I.Independent R x)
    (v : ∀ j, φ.Vec Y (x j) (τ j)) (z : ∀ j, ∀ᶠ i in I.𝒰, g i (x j i) = 0) : Fintype.card κ + finrank R Q ≤ finrank R M := by
  obtain ⟨k, hk, f, π, h⟩ := exists_ker onto
  obtain ⟨T, hT⟩ := Finite.exists_le τ
  have v (j) := (v j).mono ((hT j).trans (le_abs_self T))
  obtain ⟨n, b, ν, hn, hb, le, lt⟩ := exists_pows I R |T| (ε := k * |T| + 1) (by positivity)
  have := card_mul_le l f (abs_nonneg T) v hn le hb (noRel_of_independent l ind v hn hb lt)
    (fun j => ⟨fun i => π i (x j i), Index.Null.zero.congr ((h.and (z j)).mono fun i h => by simp [h.1 _ h.2])⟩) (by simp)
  rw [finrank_fin_fun] at this
  omega

end ShtukaTheory.Lang

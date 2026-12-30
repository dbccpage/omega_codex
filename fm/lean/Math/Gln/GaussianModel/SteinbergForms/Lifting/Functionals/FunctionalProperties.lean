import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.Uniqueness
import Gln.GaussianModel.SteinbergForms.Lifting.Functionals.HomogeneousLimit

universe u

noncomputable section

namespace SteinbergForms.Lifting.Nets.Functional
open CategoryTheory Limits RamanujanBound Finset Degrees Filter Topology

variable {ι κ : Type} [Fintype κ] [DecidableEq κ] {n W : ℕ}

abbrev mono {A : Nets κ n} {S : ι → A.Parts} {ν V} (F : Functional S ν V) (l : V ≤ W) : Functional S ν W := ⟨F, F.smul, fun C => (F.valid' C).mono l⟩

variable (ι κ n W)

theorem nearIso : ∃ V : ℕ, ∀ {A : Nets κ n} {S : ι → A.Parts} {ν} (F : Functional S ν W) {C : Type u} [Category.{0} C] [Abelian C] [SemiLength C]
    {M N : A.Mod C} (u : M ⟶ N), Tors S M → Tors S N → |F M.ranks - F N.ranks| ≤ V * (A.defect V N + ∑ a ∈ window κ V, isoError (u.app a)) :=
  (Adds.nearIso.{u, 0} ι κ n W).imp fun _ h _ _ _ F _ _ _ _ _ _ u s t => (le_add_of_nonneg_right (defect_nonneg ..)).trans (h F.valid.1 u s t)

variable [Finite ι] [NeZero n]

theorem compare : ∃ V : ℕ, ∀ {A : Nets κ n} {S : ι → A.Parts} {ν} (F G : Functional S ν W) {D : Type u} [Category.{0} D] [Abelian D] [SemiLength D]
    (M : A.Mod D) {Λ : Type} (l : Filter Λ) {C : Λ → Type u} [∀ j, Category.{0} (C j)] [∀ j, Abelian (C j)] [∀ j, SemiLength (C j)] (N : ∀ j, A.Mod (C j)),
      (∀ i, ∃ k : ℕ, ∀ j a, (N j).act a a ((S i).ϖ ^ k) = 0) → (∀ m, Tendsto (fun j => (N j).ranks m) l (𝓝 (M.ranks m))) →
        ∀ δ > 0, ∀ᶠ j in l, |F (N j).ranks - G M.ranks| ≤ V * A.defect V M + δ := by
  have := Fintype.ofFinite ι
  refine (exists_limit ι κ n W univ).imp fun V h A S ν F G D _ _ _ M Λ l C _ _ _ N z t δ p => mem_iff_ultrafilter.2 fun 𝒰 u => ?_
  choose E X e using fun j => (N j).exists_copy
  replace t (m) := (t m).mono_left u
  let Y := Mod.family (𝒰 := 𝒰) X fun a => isBdd_of_tendsto ((t (.single (A.degrees.one_mem a))).congr fun j => by rw [← e]; simp)
  have s : Tors S Y := fun i => (z i).imp fun k z a => BddFamily.hom_ext fun j => Mod.act_of_ranks ((e j).trans (one_smul ℝ _).symm) ((S i).pow_hom k a) (z j a)
  have r : Y.ranks = M.ranks := funext fun m => tendsto_nhds_unique ((Y.tendsto_ranks m).congr fun j => congrFun (e j) m) (t m)
  replace h := h F G (fun _ => true) s (by simp)
  rw [r, defect_of_ranks (r.trans (one_smul ℝ _).symm), one_mul] at h
  exact (((F.tendsto s).congr fun j => congrArg F (e j)).sub_const _).abs.eventually_le_const (lt_add_of_le_of_pos h p)

theorem unique : ∃ V : ℕ, ∀ {A : Nets κ n} {S : ι → A.Parts} {ν} (F G : Functional S ν W) {C : Type u} [Category.{0} C] [Abelian C] [SemiLength C]
    {N : A.Mod C}, Tors S N → |F N.ranks - G N.ranks| ≤ V * A.defect V N :=
  (compare.{u} ι κ n W).imp fun _ h _ _ _ F G _ _ _ _ N t => le_of_forall_pos_le_add <|
    h F G N (pure ()) (fun _ => N) (fun i => (t i).imp fun _ z _ => z) fun _ => tendsto_const_nhds

theorem late : ∃ V : ℕ, ∀ {A : Nets κ n} {S : ι → A.Parts} {ν} (G : Functional S ν W) {F : ∀ x : Stage, A.Mod x.cat → ℝ}, (∀ x, Valid S ν W (F x)) →
    (∀ x, Copies S (F x)) → ∀ {C : LenCat ℚ} {N : A.Mod C}, Tors S N → ∀ δ > 0, ∀ᶠ x in Stage.late,
      |F x (N.map (x.emb C)) - G N.ranks| ≤ V * A.defect V N + δ := by
  obtain ⟨V, h⟩ := unique.{0} ι κ n (7 * W)
  refine ⟨5 * (V + W), fun {A S ν} G F v c C N t δ p => mem_iff_ultrafilter.2 fun 𝒰 u =>
    ((tendsto_limitFunctional v u t).sub_const _).abs.eventually_le_const (lt_add_of_le_of_pos ?_ p)⟩
  obtain ⟨H, -, l⟩ := exists_functional v u c
  refine (abs_sub_le ..).trans ((add_le_add (l t) (h H (G.mono (by omega)) t)).trans (.trans ?_ (mul_defect_le (k := 4) (V := V + W) (by omega) N)))
  rw [Nat.cast_ofNat]; linarith [defect_le (V.le_add_right W) N, defect_le (W.le_add_left V) N]

theorem continuous : ∃ V : ℕ, ∀ {A : Nets κ n} {S : ι → A.Parts} {ν} (F : Functional S ν W) {D : Type u} [Category.{0} D] [Abelian D] [SemiLength D]
    (M : A.Mod D) {Λ : Type} (l : Filter Λ) {C : Λ → Type u} [∀ j, Category.{0} (C j)] [∀ j, Abelian (C j)] [∀ j, SemiLength (C j)] (N : ∀ j, A.Mod (C j))
    (k : ℕ), (∀ j i a, (N j).act a a ((S i).ϖ ^ k) = 0) → (∀ m, Tendsto (fun j => (N j).ranks m) l (𝓝 (M.ranks m))) →
      ∀ δ > 0, ∀ᶠ j in l, |F (N j).ranks - F M.ranks| ≤ V * A.defect V M + δ :=
  (compare.{u} ι κ n W).imp fun _ h _ _ _ F _ _ _ _ M _ l _ _ _ _ N k z => h F F M l N fun i => ⟨k, (z · i)⟩

theorem eventually_near : ∃ V : ℕ, ∀ {A : Nets κ n} {S : ι → A.Parts} {ν} (F : Functional S ν W) {D : Type u} [Category.{0} D] [Abelian D] [SemiLength D]
    (M : A.Mod D) (k U : ℕ), ∀ δ > 0, ∀ᶠ ρ in 𝓝 M.ranks, ∀ {C : Type u} [Category.{0} C] [Abelian C] [SemiLength C] (N : A.Mod C) (c : ℝ), 0 < c →
      (∀ i a, N.act a a ((S i).ϖ ^ k) = 0) → N.ranks = c • ρ → |F ρ - F M.ranks| ≤ V * A.defect V M + δ ∧ A.defect U N ≤ c * (A.defect U M + δ) := by
  refine (continuous.{0} ι κ n W).imp fun V h A S ν F D _ _ _ M k U δ p => ?_
  obtain ⟨_, L, e⟩ := M.exists_copy
  let Λ := {x | ∃ (C : LenCat ℚ) (N : A.Mod C), (∀ i a, N.act a a ((S i).ϖ ^ k) = 0) ∧ N.ranks ∘ Numbered.block = x}
  choose E X z r using fun x : Λ => x.2
  replace r (x m) := ((X x).ranks_numbered m).symm.trans (congrFun (r x) m.numbered)
  have a := h F L (comap Subtype.val (𝓝 (M.ranks ∘ Numbered.block))) X k z (fun m => by
    rw [e, ← M.ranks_numbered]; exact (tendsto_pi_nhds.1 tendsto_comap m.numbered).congr fun x => (r x m).symm) δ p
  let d (ρ : A.degrees.Block → ℝ) := ∑ a ∈ window κ U, ∑ k,
    (∑ I : Finset (Fin n), ρ (.single (A.degrees.one_mem (a + Pi.single k #I))) - 2 * ρ (A.isChain a k).block)
  have o {C : Type u} [Category.{0} C] [Abelian C] [SemiLength C] (N : A.Mod C) : A.defect U N = d N.ranks := by simp [d, defect, Mod.homology, Mod.ranks_koszul]
  filter_upwards [((Pi.continuous_precomp Numbered.block).tendsto M.ranks).eventually (eventually_comap.1 a),
    ((show Continuous d by fun_prop).tendsto M.ranks).eventually_le_const (lt_add_of_pos_right _ p)] with ρ a b C _ _ _ N c q t s
  refine ⟨?_, by grw [o, o, s, ← b]; simp [d, mul_sum, mul_sub, mul_left_comm]⟩
  obtain ⟨G, P, f⟩ := N.exists_copy
  have g := P.ranks_map (G.toRescale c⁻¹ (inv_pos.2 q)).toFunctor
  rw [f] at g
  let x : Λ := ⟨ρ ∘ Numbered.block, _, _, fun i a => Mod.act_of_ranks g ((S i).pow_hom k a) (t i a), by rw [g, s, inv_smul_smul₀ q.ne']⟩
  have : (X x).ranks = ρ := funext fun m => (r x m).trans (mul_left_cancel₀ q.ne' (s ▸ N.ranks_numbered m : (c • ρ) _ = (c • ρ) m))
  simpa only [this, e, defect_of_ranks (e.trans (one_smul ℝ _).symm), one_mul] using a x rfl

omit [Finite ι] [NeZero n] in
theorem comap (ι' κ' : Type) [Fintype κ'] [DecidableEq κ'] (n' m : ℕ) (d : (κ → ℕ) →+ κ' → ℕ) : ∃ V : ℕ, ∀ {A : Nets κ n} {S : ι → A.Parts} {ν}
    (F : Functional S ν W) {A' : Nets κ' n'} {S' : ι' → A'.Parts} (f : A.Hom A' d m) (σ : ι → ι'), (∀ i, f.Keeps (S i) (S' (σ i))) →
      ∃ G : Functional S' (fun p => ν (p ∘ σ) ∘ₗ LinearMap.funLeft ℝ ℝ d) V, (F.IsLong → G.IsLong) ∧
        ∀ ρ, G ρ = F (ρ ∘ f.block) := by
  obtain ⟨a, size⟩ : ∃ V : ℕ, ∀ {A : Nets κ n} {A' : Nets κ' n'} (f : A.Hom A' d m) {C : LenCat ℚ} (N : A'.Mod C),
      W * A.size W ((f.res 0).obj N) ≤ V * A'.size V N := by
    by_contra! h
    choose A A' f C N h using h
    obtain ⟨p, q⟩ := Tiny.of_lt (fun i U => (A' i).size_nonneg U (N i)) (fun _ => size_mono _ _) h
    exact q (.mul (.sum fun a _ => (exists_window (0 + d a)).elim fun U m => (p U).of_le (by simp) fun i => len_le_size _ (N i) m) _)
  obtain ⟨b, defect⟩ : ∃ V : ℕ, ∀ {A : Nets κ n} {A' : Nets κ' n'} (f : A.Hom A' d m) {C : LenCat ℚ} (N : A'.Mod C),
      W * A.defect W ((f.res 0).obj N) ≤ V * A'.defect V N := by
    by_contra! h
    choose A A' f C N h using h
    exact (regular_of_lt h).2 ((((regular_of_lt h).1.res f 0).defect W).mul W)
  refine ⟨a + b, fun {A S ν} F A' S' f σ k => ?_⟩
  have t {C : LenCat ℚ} {N : A'.Mod C} (t : Tors S' N) : Tors S ((f.res 0).obj N) := fun i => (k i).torsion (t _) 0
  have l {C : LenCat ℚ} (N : A'.Mod C) := (defect f N).trans (defect_le (b.le_add_left a) N)
  refine ⟨⟨fun ρ => F (ρ ∘ f.block), fun c _ => F.smul c _, fun C => ⟨⟨fun {N} s => ((F.valid' C).abs_le (t s)).trans ((size f N).trans (size_le (by omega) N)),
    fun {M _ P} s ⟨_, _, e⟩ => ((F.valid' C).ext (t s) (f.isShort e 0).ext).trans (by linarith [l M, l P])⟩, fun {N p} s z =>
      le_of_eq_of_le ?_ (((F.valid' C).side (p := p ∘ σ) (t s) fun i => (k i).kills (z _) 0).trans (l N))⟩⟩, fun h C j N P s e =>
    (h C j (fun j => (f.res 0).obj (N j)) (fun j => (f.res 0).obj (P j)) (t s) fun j l => let ⟨_, _, e⟩ := e j l; (f.isShort e 0).ext).trans ?_, fun _ => rfl⟩
  · exact congrArg (|_ - ν _ ·|) (funext fun a => congrArg (len <| N.obj ·) (zero_add (d a)).symm)
  · simp only [mul_add, mul_sum (range j)]; exact add_le_add (l _) (sum_le_sum fun _ _ => l _)

end SteinbergForms.Lifting.Nets.Functional

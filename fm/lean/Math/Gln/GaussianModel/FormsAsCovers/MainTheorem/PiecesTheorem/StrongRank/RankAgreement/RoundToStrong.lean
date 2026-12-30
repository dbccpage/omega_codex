import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.RankAgreement.FibreComparison

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong
open CategoryTheory GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Topology Generic Finset
open FormsAsCovers.Summit.Strong.Defect (twists slots home)
open Grand.Limit (Divisors)
open scoped NNReal
local notation "Cvx" => Grand.Limit.IsConvex

section
variable {P K₀ : Type} [OpField K₀] [Divisors P] {d N w : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex}

theorem Rules.mono {D : Scale ℕ (𝕐.all.rich H)} {K : ℕ → Type} [∀ m, OpField (K m)] [∀ m, Algebra ℚ (K m)] {M : Generic.Weak N D.𝒰 fun m => D.stage (K m)ᵐᵒᵖ m}
    {ρ : M.FiniteModuleReading (reach d)} {l L ε p σ} {q : M.Parts → Prop} (h : Rules w ρ l L ε p σ) {v} (wide : w ≤ v) (le : ∀ Z, q Z → p Z) : Rules v ρ l L ε q σ :=
  ⟨h.add, h.zero, fun s _ _ _ _ _ a b c e f g k => h.near s a b c e f g (k.mono fun _ k n i => k n (Icc_subset_Icc_right wide i)),
    fun x y a b c e k => h.close (le _ x) (le _ y) a b c e (k.mono fun _ k n i => k n (Icc_subset_Icc_right wide i))⟩

end

section
variable {P K₁ : Type} [OpField K₁] [Divisors P] {d N : ℕ} [NeZero d] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter} {h : B.SplitsAt tripleUltrafilter}
  {R : Inner 𝕐 H A} {J : Site ↪ Site} {W : RamanujanBound.GrMod (𝕐.all.deg H) (ModuleCat.{0} K₁ᵐᵒᵖ)} {ι : K₁ →+* UltraPower B.E tripleUltrafilter}

structure Base.IsGood (base : Base (R.acts h J) W ι) (Θ : Ray 𝕐 H N) : Prop where
  inverts : Θ.pole.Inverts W
  good (a : Deg H) : Cvx a.1 → (𝕐.all.axes H).Good W a
  finite (a : Deg H) : RamanujanBound.elen (W.obj a) ≠ ⊤
  pole (m : ℕ) : ∀ y ∈ insert Θ.form (Θ.D.κ m).unit, IsPole base.T y

theorem _root_.FormsAsCovers.Summit.Prime.Inner.IsReady.isGood {f} {Θ : Ray 𝕐 H N} (k : R.IsReady h f Θ) (J) : (R.base h J).IsGood Θ := by
  obtain ⟨poles, suit⟩ := k.suit
  have reg := Inner.isRegular_near J suit.regular
  exact ⟨Inner.Poles.inverts_near (Φ := Θ.pole) J suit.pole.1, fun _ => reg.good, reg.finite, fun m y i => let ⟨_, a, b⟩ := (suit.units m y i).1; (Inner.Poles.isPole J a b).2⟩

end

set_option maxHeartbeats 1200000 in
theorem eventually_strong (d K : ℕ) [NeZero d] (wide : reach d ≤ K + 2 * d + 2) {C : ℝ} (C0 : 0 ≤ C) : ∀ᶠ N : ℕ in atTop, ∀ [NeZero N] {w j : ℕ} {C' : ℝ} {P K₁ : Type} [Divisors P]
    [OpField K₁] {𝕏 : Model P d} {𝕐 : 𝕏.Over} {H : (convex P).Convex} {B : Ground} {A : B.Tame tripleUltrafilter} [Algebra ℚ (Op A.L)]
    [∀ (c : B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] {h : B.SplitsAt tripleUltrafilter} {f : 𝕐.C →ₒ B.E} {Θ : Ray 𝕐 H N} {R : Inner 𝕐 H A} (k : R.IsReady h f Θ) {J} (φ : Fresh (R.acts h J))
    {W} {ι : K₁ →+* _} {base : Base (R.acts h J) W ι} (_ : base.IsGood Θ) {good}
    {X Y : Generic.Part W} {δ ε l L L' u : ℝ} {c : Bool → B.Cell tripleUltrafilter} {O : ∀ b, CellChoice f (c b)}
    (μ : ∀ b, (O b).StrongRankData K Θ.D C l L ε Θ.Φ) (ρ : ∀ b, ((O b).weak (k.weak (c b)) rfl).FiniteModuleReading (K + 2 * d + 2)) {π : ∀ b m, Rep ((O b).𝕋 m).base.C h.ring}
    (e : ∀ b m, (R.acts h J).Gives (π b m).ψ ((R.cone h (c b) m).map ((O b).φ m))) {r : ℝ≥0}
    {ν : ∀ n, ℤˣ → Generic.Part (twists W (slots Θ.𝔹.h j n)) → Generic.Part (twists W (slots Θ.𝔹.h j n)) → ℝ},
    (∀ b m {n} (P E : Matrix (Fin n) (Fin n) h.ring), Weak.Invariant (Mx.img ((P.map φ.hom).map (π b m).ψ) ⊓ (π b m).fixed (E.map φ.hom))) →
    Yields Θ.𝔹 j good (N + (N + (K + 2 * d + 2) + w) + 1) ε Y X (C' * δ) → (∀ {n Z}, good n Z → Shuts Θ.pole Z) → (∀ Z ∈ [X, Y], Shuts Θ.pole Z) →
    (∀ x ∈ ι.range, φ.e x ∈ ι.range) → letI up := base.up (R.farChart h J)
    φ.IsFixed (R.farChart h J) (up X) → φ.IsFixed (R.farChart h J) (up Y) → 0 < δ → 0 < ε → 0 ≤ l → 0 < r → u ∈ Set.Icc 0 1 →
    (∀ b {α β : Type} [Fintype α] [Fintype β] (T : Matrix β α h.ring), IsTame ι.range (T.map h.ring.subtype) →
      Tendsto (π b · |>.rank T) Θ.D.𝒰 (𝓝 ((cond b r 1 : ℝ≥0) * (Rep.generic h.ring).rank T))) →
    (∀ t ∈ Icc 1 N, Generic.koszul Θ.𝔹 (Y.mod X) (t • Θ.𝔹.h) ≤ .ofReal δ) → (∀ n, IsMeasure Θ.𝔹 (good n) w ε (ν n)) →
    (∀ n (cv : ∀ i, Cvx (slots Θ.𝔹.h j n i).1), letI M (b) := (O b).weak ((k.sum cv).weak (c b)) rfl
      ∀ F : ∀ b, Fibre (K := fun m => ((O b).𝕋 m).base.C) ι.range ((R.acts h J).sum (slots Θ.𝔹.h j n)) Θ.D.𝒰 (M b).V (cond b r 1), (∀ b, (F b).ρ = π b) →
      ∀ ρ, Round (D := Θ.D) (K := fun b m => ((O b).𝕋 m).base.C) (M := M) h.matrices ((R.farChart h J).sum cv) (base.sum cv) F ρ Θ.𝔹 (good n) w ε (l / CellChoice.unit d N K C)
        ((φ.sum cv).part h.matrices ((R.farChart h J).sum cv)) u L' (ν n)) → ∀ s, ∃ n,
    letI p (b Z m) := (R.farChart h J).special h.matrices (π b m) (Acts.Gives.chart (e b m)) (up Z)
    |(μ true).τ s ((ρ true).mod (p true Y) (p true X)) + r * (u * (μ false).τ (-s) ((ρ false).mod (p false Y) (p false X)) +
      CellChoice.unit d N K C * ν n s (home _ j n Y) (home _ j n X))| ≤ (8 * C' * CellChoice.unit d N K C + 8 * (K + 2 * d + 2 : ℕ) ^ 2 * N) * r * δ := by
  filter_upwards [eventually_nonempty_reading d (K + 2 * d + 2), eventually_nonempty_reading d (reach d)] with N long short
  intro _ w j C' P K₁ _ _ 𝕏 𝕐 H B A _ _ h f Θ R k J φ W ι base low good X Y δ ε l L L' u c O μ ρ π e r ν odd yields shuts closed keeps fixX fixY δ0 mem l0 r0 u01 tends flaw other round s
  obtain ⟨poles, suit⟩ := k.suit
  have ch := Weak.isConvex_of_ample Θ.ample.1
  let Φ : Pole 𝕐.all H := Θ.pole
  have above : Φ.Inverts (R.farCone J).module := Inner.Poles.inverts (Φ := Φ) J suit.pole.1 _
  have inv : Φ.Inverts W := low.inverts
  have U := CellChoice.unit_pos (d := d) (N := N) (K := K) C0
  obtain ⟨n, agree⟩ := exists_agree h.matrices (R.farChart h J) base φ (𝔹 := Θ.𝔹) Θ.ample.1 yields (l / CellChoice.unit d N K C)
    ((L * (CellChoice.loss d K * N) + l * (5 * reach d ^ 2 * N + 1)) / CellChoice.unit d N K C) L' u01.1 u01.2 above keeps inv shuts (Acts.Gives.full _) fixX fixY Θ.central
  have cv (i) : Cvx (slots Θ.𝔹.h j n i).1 := (convex P).Convex.nsmul_mem ch i.1.1
  have e' (b m) : ((R.acts h J).sum (slots Θ.𝔹.h j n)).Gives (π b m).ψ (((R.sum h cv).cone h (c b) m).map ((O b).φ m)) := fun {x y t} p q i => by
    change _ = (((R.sum h cv).on (c b) m x y fun _ => t).map R.hide).map ((O b).φ m)
    rw [Acts.map_sum, Inner.on_sum, diagOf_map _ (map_zero _), diagOf_map _ (RingHom.map_zero _)]
    exact congrArg diagOf (funext fun u => e b m (Weak.Cone.up (cv u) p) (Weak.Cone.up (cv u) q) (Model.Over.mem_shift i _))
  let M (b) := (O b).weak (k.weak (c b)) rfl; let M' (b) := (O b).weak ((k.sum cv).weak (c b)) rfl
  let F (b) : Fibre (K := fun m => ((O b).𝕋 m).base.C) ι.range _ Θ.D.𝒰 (M b).V _ := ⟨π b, fun m => Acts.Gives.chart (e b m), fun _ => Acts.Gives.full _, base.acts, tends b⟩
  let F' (b) : Fibre (K := fun m => ((O b).𝕋 m).base.C) ι.range _ Θ.D.𝒰 (M' b).V _ := ⟨π b, fun m => Acts.Gives.chart (e' b m), fun _ => Acts.Gives.full _, (base.sum cv).acts, tends b⟩
  have pole (m y i) := And.intro (Inner.Poles.isPole J (suit.units m y i).1.choose_spec.1 (suit.units m y i).1.choose_spec.2).1 (low.pole m y i)
  have ρ' (b) := (long (M' b)).some
  specialize agree (D := Θ.D) (K := fun b m => ((O b).𝕋 m).base.C) (M := M') (ρ := fun b => (short (M' b)).some) (ν := ν n) F' (fun b => (μ b).rules ((k.sum cv).weak (c b)) rfl _ ((k.sum cv).uniform (O b) K) (ρ' b)
    (short (M' b)).some wide C0 l0 mem (fun _ => rfl) |>.mono le_self_add fun Z o m t p => by
      obtain ⟨E, -, eq⟩ := o p
      rw [Weak.Cone.rowOf, eq m]; erw [Submodule.map_comap_eq, Weak.Cone.range_val]
      rw [← e' b m p p (𝕐.all.one_mem_sub _), ← (φ.sum cv).fixes p p (𝕐.all.one_mem_sub _) (one_mem _)]; exact odd b m _ E)
    (fun b m => ⟨rfl, fun y i => ⟨pole m y i, (suit.units m y i).2⟩⟩) r0 ((other n).mono le_add_self)
    ((round n cv F' (fun _ => rfl) fun b => (short (M' b)).some).mono le_add_self) s
  have near (b s) := Fibre.fibre_comparison (D := Θ.D) (K := fun m => ((O b).𝕋 m).base.C) (M := M b) (M' := M' b) (J := R.farChart h J) (𝔹 := Θ.𝔹) h.matrices (Acts.Gives.full _) base (F b)
    ch cv (F' b).I (F' b).full (ρ b) (ρ' b) ((μ b).rank s) (fun _ => ⟨rfl, rfl, rfl⟩) (fun m y i => ⟨pole m y i, (suit.units m y i).2⟩) above inv (closed X (by simp))
    (closed Y (by simp)) (mul_pos (by cases b; exacts [one_pos, r0]) δ0) flaw
  have fin {x y a b v A : ℝ} (p : |x - a| ≤ A * (2 * (r * δ))) (q : |y - b| ≤ A * (2 * (1 * δ)))
      (k : |a / CellChoice.unit d N K C + r * (u * (b / CellChoice.unit d N K C) + v)| ≤ C' * δ * (8 * r)) :
      |x + r * (u * y + CellChoice.unit d N K C * v)| ≤ (8 * C' * CellChoice.unit d N K C + 4 * A) * r * δ := by
    generalize CellChoice.unit d N K C = T at U k
    have := (abs_nonneg _).trans q
    rw [show x + r * (u * y + T * v) = x - a + r * (u * (y - b)) + T * (a / T + r * (u * (b / T) + v)) by field]
    grw [abs_add_three, abs_mul, abs_mul, abs_mul, p, q, k, abs_of_pos U, abs_of_nonneg u01.1, u01.2, NNReal.abs_eq]; exact le_of_eq (by ring)
  exact ⟨n, (fin (near true s) (near false (-s)) agree).trans_eq (by ring)⟩

end FormsAsCovers.Summit.Prime.Strong

import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.ValueTransfer

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Interior.Sited
open Filter GaussianFoundations.Laurent
open FormsAsCovers.Summit.Products.Lat (grid Dir)
open FormsAsCovers.Summit.Prime.Lift (IsTurned Setting HasFull)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {𝔼 : Products.Lat.Stage F} {𝒬 : Term.Query 𝔼}
  {I : Numbers} {π : Term.TestConstants d F.r₁} {D₁ D₂ : Deg H} {z₁ z₂ : ι → Deg H} {β : ι → ℕ} {x : 𝒬.Spot} {s : Sited I π D₁ D₂ z₁ z₂ β x} {n : ι} {N lead : ℕ} (V : View x.own n)
  [Algebra ℚ (Op V.A.L)] [∀ (c : V.B.Cell tripleUltrafilter) m, Algebra ℚ (Op (c.Λ m).L)] (Θ : Strong.Ray X.self H N) (c : V.B.Cell tripleUltrafilter)

def QuotientReading.HasTestValue (R : s.QuotientReading) (ground : Summit.Generic.Test (X.self.all.axes H) → Prop) (k : ℝ) (label : Products.Lat.Point) (row : rows F) (E η m B v δ : ℝ) : Prop :=
  ∀ ⦃t⦄ ⦃L e : ℝ⦄, letI g := value n (R.U.step + R.U.w); letI o := (R.course label (s.drift R.U)).twist n; ground t → 0 < L →
    (∀ (b : ℕ) h, Cvx (h - g).1 → ∀ {R : Type} [Ring R] [Algebra ℚ R] [RamanujanBound.BigLength R] {Q : ((𝔼.Y n).all.axes H).Mod R}, (Summit.Generic.kind (𝔼.Y n) Θ.z (b • Θ.W)).Has h Q →
      |k * t.shifted (𝔼.Y n) o Q| ≤ L * Transport.size h Q) → E * (max η (cond R.U.i I.μ₁ I.μ₂) * m) ≤ e →
    V.FaceValueNear Θ c (V.odd.ker (1 * s.B.σ R.U.i n)) (s.B.corner s.f.b) g (value n row) (fun _ _ _ _ Q => k * t.shifted (𝔼.Y n) o Q) e v (E * (L + B) * e + δ)

variable (s) in
theorem exists_neutral {p : x.Place π} (e : s.place = p)
    (N : ∀ k, Term.Neutral (𝒬.site x.r (x.g + grid 𝒬.M.q' 0 (p.side.row k) 0)) 𝒬.M ((p.side.endo 𝒬.ready 𝒬.ν 𝒬.ν').pull (𝒬.site x.r x.g).N) x.m) :
    ∃ M : ∀ k, Term.Neutral (𝒬.site x.r (x.g + grid 𝒬.M.q' 0 (s.place.side.row k) 0)) 𝒬.M ((s.place.side.endo 𝒬.ready 𝒬.ν 𝒬.ν').pull (𝒬.site x.r x.g).N) x.m, ∀ k, (M k).Q = (N k).Q := by
  subst e; exact ⟨N, fun _ => rfl⟩

def turnCostConst (d k : ℕ) : ℝ := (d + 1) * Transport.cost d d * Transport.cost d k

theorem turnCostConst_pos (d k) : 0 < turnCostConst d k := mul_pos (mul_pos d.cast_add_one_pos (Transport.cost_twist_constant_pos ..)) (Transport.cost_twist_constant_pos ..)

variable {V Θ c} {E η m B v δ B₁ ρ : ℝ}

theorem QuotientReading.HasTestValue.worths {R : s.QuotientReading} {ground k label row} (h : R.HasTestValue V Θ c ground k label row E η m B v δ) {t b o} {g a : rows F} (p : rows F) {j : ℕ}
    (turned : ∃ u, ground u ∧ IsTurned X Θ.W.1 Θ.z t u k b) (pos : 0 ≤ Θ.W.1) (step : R.U.step + R.U.w = g) (twist : (R.course label (s.drift R.U)).twist n = o)
    (full : HasFull X Θ.z Θ.W (value n g) t B₁) (le : E * (max η (cond R.U.i I.μ₁ I.μ₂) * m) ≤ ρ) (sum : b + -value n a = o) (dom : j • g = a + p) :
    V.TestValueConditions Θ c (V.odd.ker (1 * s.B.σ R.U.i n)) (s.B.corner s.f.b) (value n g) (value n row) t (-value n a) ρ v (E * (B₁ * turnCostConst d j + B) * ρ + δ) := by
  subst step twist
  obtain ⟨u, plain, turned⟩ := turned
  have below : Transport.Dom ((𝔼.Y n).all.rich H) ((j : ℝ) • value n (R.U.step + R.U.w)) (-value n a) :=
    (Summit.Strong.dom_of (Y := 𝔼.Y n) (value_convex n a) (by rw [Nat.cast_smul_eq_nsmul, ← map_nsmul, dom, map_add, add_sub_cancel_left]; exact value_convex n p)).neg
  exact (h plain (mul_pos full.1 (turnCostConst_pos d j)) (fun _ _ cv _ _ _ _ _ has => by
    rw [← sum, ← turned.eq ⟨Θ.le.1, pos⟩ (Split.ample_of (A := (𝔼.Y n).all.rich H) (R.U.isAmple n) cv) has]
    exact full.above (Y := 𝔼.Y n) ⟨Θ.le.1, pos⟩ (R.U.isAmple n) j.cast_nonneg below cv has) le).worths turned sum pos
    (R.U.isAmple n) le_rfl

variable (s V Θ c) in
set_option maxHeartbeats 800000 in
def HasDensityValues (twisted : Option (Fin 2) → Summit.Generic.Test (X.self.all.axes H) → Deg H → Prop) (lead : ℕ) (E η η₁ m A₁ B A₃ : ℝ) (u₁ : Fin (d + 1) → ℝ) (y : Bool → ℝ)
    (u δ₁ δ₂ δ₃ : ℝ) : Prop :=
  ∀ ⦃Q : Inner (𝔼.Y n) H V.A⦄ {N' K} {poles : Q.Poles V.Z.splits} {z W : Deg H} {𝕀 : Lift.Sizes} {Θ' : Strong.Ray X.self H N'} {S : Setting poles z W Θ.Φ (value n s.f.layout.g) K} {L R J}
    {t₁ t₂ τ} {B₁ B₂ B₃ ρ ρ₂ C γ : ℝ}, letI Λ := s.f.layout; letI long := I.k • value n Λ.v + value n Λ.e; letI b₁ := -(I.A • I.k • value n Λ.v) + lead • value n Λ.e
    letI b₂ := boxRowCount X I.N • value n Λ.g - F.deg (s.B.corner (s.f.b + boxRowCount X I.N * (s.f.y + s.f.y))) n; letI cost := turnCostConst d (lead + boxRowCount X I.N)
    Λ.Holds 𝕀.o 𝕀.T 𝕀.q 𝕀.K L R C V J S.x (value n Λ.v) (value n Λ.e) (value n Λ.g) (value n Λ.base) → (∀ i, S.R i = (J i).inner) ∧ S.corner = F.deg (s.B.corner s.f.b) n →
    (∀ m, S.D.w m + 1 = N * (Θ.β * (m + 1))) → Θ'.𝔹.h = long ∧ Θ'.z = Θ.z ∧ Θ'.W = Θ.W ∧ Θ'.β = Θ.β → C * (I.μ₁ * x.m * V.w) ≤ 𝕀.δ ∧ C * (I.μ₂ * x.m * V.w) ≤ γ →
    I.o = (Summit.Far.Lift.numbers d).o → Summit.Generic.reach d + lead + boxRowCount X I.N + d + I.o ≤ L →
    twisted (some 1) t₁ b₁ ∧ twisted (some 0) t₂ b₂ ∧ twisted none τ (b₂ + b₁) →
    HasFull X Θ.z Θ.W long t₁ B₁ ∧ HasFull X Θ.z Θ.W (value n Λ.g) t₂ B₂ ∧ HasFull X Θ.z Θ.W (long + value n Λ.g) τ B₃ →
    E * (max η₁ I.μ₁ * m) ≤ ρ ∧ E * (max η I.μ₂ * m) ≤ ρ₂ ∧ E * (max η I.μ₁ * m) ≤ ρ →
    Lift.TestValueConditions Θ' S c 𝕀 γ t₁ t₂ τ (value n Λ.base) (·.toNat • value n (flat (grid (I.q₀ * (I.k * I.T)) (I.q₀ * (I.k * I.T)) 0 0, Λ.top))) ρ ρ₂ u₁ y u
      (E * (B₁ * cost + A₁) * ρ + δ₁) (E * (B₂ * cost + B) * ρ₂ + δ₂) (E * (B₃ * cost + A₃) * ρ + δ₃)

set_option maxHeartbeats 3200000 in
theorem worths (suit : I.Suit X lead) {mesh fine ticks} {neutral : ∀ k, _} {g₁ g₂ g₃} {k₁ k₂ k₃ η₁ A₁ A₃ δ₁ δ₂ δ₃ u : ℝ} {y : Bool → ℝ} {u₁ : Fin (d + 1) → ℝ}
    (second : ∀ i, (s.onSpot suit (s.second suit i) mesh).HasTestValue V Θ c g₂ k₂ (cond i (Dir.one.by 1) 0)
      (boxRowCount X I.N • s.f.layout.g + i.toNat • flat (grid (I.q₀ * (I.k * I.T)) (I.q₀ * (I.k * I.T)) 0 0, s.f.layout.top)) E η m B (y i) δ₂)
    (first : letI L := s.f.layout; ∀ k, (s.onSide suit k ticks fine (neutral k)).HasTestValue V Θ c g₁ k₁ (grid 𝒬.M.q' 0 (s.place.side.row k) 0 + s.column lead)
      (lead • (I.k • L.v + L.e) + (k + I.o) • L.g + L.base) E η₁ m A₁ (u₁ k) δ₁)
    (double : letI L := s.f.layout; (s.onSpot suit (s.double suit) mesh).HasTestValue V Θ c g₃ k₃ (s.column lead) (lead • (I.k • L.v + L.e) + boxRowCount X I.N • L.g + L.base) E η m A₃ u δ₃)
    (pos : 0 ≤ Θ.W.1) {twisted : Option (Fin 2) → Summit.Generic.Test (X.self.all.axes H) → Deg H → Prop}
    (one : ∀ ⦃t b⦄, twisted (some 1) t b → ∃ u, g₁ u ∧ IsTurned X Θ.W.1 Θ.z t u k₁ b)
    (two : ∀ ⦃t b⦄, twisted (some 0) t b → ∃ u, g₂ u ∧ IsTurned X Θ.W.1 Θ.z t u k₂ b) (three : ∀ ⦃t b⦄, twisted none t b → ∃ u, g₃ u ∧ IsTurned X Θ.W.1 Θ.z t u k₃ b) :
    s.HasDensityValues V Θ c twisted lead E η η₁ m A₁ B A₃ u₁ y u δ₁ δ₂ δ₃ := by
  intro Q N' K poles z W 𝕀 Θ' S L R J t₁ t₂ τ B₁ B₂ B₃ ρ ρ₂ C γ holds faces depth ray small same large turned full le
  replace turned := And.intro (one turned.1) (And.intro (two turned.2.1) (three turned.2.2))
  refine holds.worths (Θ := Θ) (a := lead) (b := boxRowCount X I.N) (Nat.pos_of_mul_pos_left (s.f.pos.1.trans_eq s.steps.1)) faces.1 faces.2 ⟨depth, ray.2⟩ ray.1 small (same ▸ large)
    (fun i => ?_) (fun k => ?_) ?_
  · simpa only [map_add (value n), map_nsmul] using! (second i).worths (a := boxRowCount X I.N • s.f.layout.g) (lead • s.f.layout.g) (j := lead + boxRowCount X I.N) turned.2.1 pos
      (s.steps_eq suit i 0).1 (s.twist_second suit mesh i n) full.2.1 le.2.1 (by rw [map_nsmul]; abel) (by rw [add_smul, add_comm])
  · rw [← same]
    simpa only [map_add (value n), map_nsmul] using! (first k).worths (a := lead • (I.k • s.f.layout.v + s.f.layout.e)) _ (j := lead + boxRowCount X I.N) turned.1 pos (s.steps_eq suit true k).2.1
      (s.twist_first suit k ticks fine _ n) (by rw [map_add, map_nsmul]; exact full.1) le.1 (by simp only [map_add (value n), map_nsmul]; module) (add_smul ..)
  simpa only [map_add (value n), map_nsmul] using! double.worths (a := lead • (I.k • s.f.layout.v + s.f.layout.e) + boxRowCount X I.N • s.f.layout.g)
    (boxRowCount X I.N • (I.k • s.f.layout.v + s.f.layout.e) + lead • s.f.layout.g) (j := lead + boxRowCount X I.N) turned.2.2 pos (s.steps_eq suit true 0).2.2 (s.twist_double suit mesh n)
    (by rw [map_add, map_add, map_nsmul]; exact full.2.2) le.2.2 (by simp only [map_add (value n), map_nsmul]; module) (by module)

end FormsAsCovers.Summit.Prime.Interior.Sited

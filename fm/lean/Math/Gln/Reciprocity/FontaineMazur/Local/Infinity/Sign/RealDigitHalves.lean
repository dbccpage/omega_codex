import Gln.Reciprocity.FontaineMazur.Local.Infinity.BoxFamily

noncomputable section

open MeasureTheory Set Real FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open FontaineMazurTheory.Local.Lattice (levels RealDigits MildEntries)

namespace FontaineMazurTheory.Local.Infinity.Sign

variable {K : Type} [Group K] {Λ : DepthSpace} {G : Ground Λ} [Registers G] {M : ℕ → ℕ} [∀ k, NeZero (M k)]

section

variable {ι : Type} [Fintype ι] {β : ℕ → G.points.Pairing} (E : Model β) {a b : ℕ → Matrix ι ι ℂ}

def app (a : ℕ → Matrix ι ι ℂ) : (ι → E.El fun k => RealDigits (M k)) →+ ι → E.El fun k => RealDigits (M k) :=
  .mk' (fun r i => comb E (fun k => a k i) r) fun _ _ => funext fun _ => by simp [comb, Finset.sum_add_distrib]

variable [∀ k, (β k).IsLocal] [levels.Moderate fun k => ZMod (M k)] (r : ι → E.El fun k => RealDigits (M k))

theorem app_app (h : MildEntries levels a) (k : MildEntries levels b) : app E a (app E b r) = app E (fun k => a k * b k) r :=
  funext fun i => comb_comb E r (c := b) (h i) k

theorem app_add (h : MildEntries levels a) (k : MildEntries levels b) : app E a r + app E b r = app E (fun k => a k + b k) r :=
  funext fun i => Finset.sum_add_distrib.symm.trans (Finset.sum_congr rfl fun j _ => (add_times E _ (h i j) (k i j)).symm)

@[simp] theorem zero_app : app E (fun _ => 0) r = 0 := funext fun _ => Finset.sum_eq_zero fun _ _ => zero_times ..

variable [DecidableEq ι]

@[simp] theorem one_app : app E (fun _ => 1) r = r := funext fun i => (comb_single E r i fun _ => 1).trans (one_times ..)

structure Swaps (ρ : Pt K → Matrix ι ι ℂ) (Φ : Set (Pt K)) (p p' : Matrix ι ι ℂ) : Prop where
  add : p + p' = 1
  mul : p * p' = 0
  even : ∀ φ ∈ Φ, ∀ ψ ∈ Φ, p * ρ (φ⁻¹ * ψ) = ρ (φ⁻¹ * ψ) * p
  odd : ∀ φ ∈ Φ, p' * ρ φ = ρ φ * p
  inv : ∀ φ ∈ Φ, ρ φ⁻¹ * ρ φ = 1

theorem Swaps.symm {ρ : Pt K → Matrix ι ι ℂ} {Φ p p'} (h : Swaps ρ Φ p p') : Swaps ρ Φ p' p := by
  obtain rfl := eq_sub_of_add_eq' h.add
  exact ⟨by simp, by simpa [mul_sub, sub_mul] using h.mul, fun φ m ψ m' => by simp [mul_sub, sub_mul, h.even φ m ψ m'],
    fun φ m => by simp [mul_sub, sub_mul, ← h.odd φ m], h.inv⟩

end

variable [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {T : Tower K Ω G} (F : Family T M ⊤)

def reals {β : ℕ → G.points.Pairing} (E : Model β) : E.El F.V →+ F.ι → E.El fun k => RealDigits (M k) :=
  .mk' (fun z i => E.map (F.coord i) z) fun _ _ => funext (by simp)

theorem forms_eq_zero {β : ℕ → G.points.Pairing} (E : Model β) (p : ℕ → Matrix F.ι F.ι ℂ) (z) :
    (∀ n, F.form E (fun k => p k n) z = 0) ↔ app E p (reals F E z) = 0 := by
  simp only [F.form_apply, funext_iff]; rfl

theorem coords_eq_zero {β : ℕ → G.points.Pairing} (E : Model β) (z) : E.map F.coords z = 0 ↔ reals F E z = 0 :=
  ⟨fun h => funext fun i => (F.proj_coords E i z).symm.trans (by simp [h]),
    fun h => E.tuple_ext fun i => (F.proj_coords E i z).trans ((congrFun h i).trans (map_zero _).symm)⟩

def IsExact : Prop := ∀ {β : ℕ → G.points.Pairing} (E : Model β) z, E.map F.adic z = 0 → (∀ i, E.map (F.coord i) z = 0) → z = 0

variable {F} [DecidableEq F.ι] [levels.Moderate fun k => ZMod (M k)] [BoundedPrimes fun k => ZMod (M k)] {κ : ℕ → Measure (Pt K)} {δ : ℕ → Λ}
  {l a : ℕ → ℝ} {Φ : ℕ → Set (Pt K)} {c : ℕ → Gal(Ω/ℚ)} {p p' : ℕ → Matrix F.ι F.ι ℂ} (exact : IsExact F)
  (obeys : Obeys F.point κ δ l (fun _ => 3) a) (far : F.IsFar fun k => .central (l k))
  (inj : Injects levels (P := fun _ => G.points) (atDepth G δ) F.adic (F.box fun k => .central (l k)))
  (inj' : Injects levels (P := fun _ => G.points) (atDepth G δ) F.coords (F.box fun k => .central (l k)))
  (ne : ∀ k, (Φ k).Nonempty) (mass : ∀ k, .ofReal (a k) ≤ κ k (Φ k)) (range : ∀ k, ∀ φ ∈ Φ k, φ.u ∈ Icc 1 3 ∧ T.gal φ.sheet = c k)
  (sw : ∀ k, Swaps F.ρ (Φ k) (p k) (p' k)) (mild : MildEntries levels p) (mild' : MildEntries levels p') (ε : ℤ) (E : Model (atDepth G δ))
include exact obeys far inj inj' ne mass range sw mild mild'

theorem half_le_rank : Nat.card F.ι * (E.entropy fun k => RealDigits (M k)) + E.dim (⨅ n, (F.form E fun k => p k n).ker) ≤
    E.rank (E.map fun k => .id _ + ε • F.act (c k) k) + E.entropy F.V := by
  choose j hj using ne
  have low k := (range k _ (hj k)).1.1
  have high k := (range k _ (hj k)).1.2
  have far' : F.IsFar fun k => .central (l k) * j k := fun k => (far k).trans (le_add_of_nonneg_right (zero_le_one.trans (low k)))
  have tame {g : ℕ → Pt K} (h : ∀ k, (g k).u ≤ 3) : MildEntries levels fun k => F.ρ (g k) := F.isMild (fun _ => trivial) h
  have flat (E : Model (atDepth G δ)) z (m : z ∈ E.group (F.box fun k => .central (l k) * j k)) :
      ∃ z' ∈ E.group (F.box fun k => .central (l k)), E.map F.adic z' = E.map (fun k => F.act (c k) k) (E.map F.adic z) ∧
        reals F E z' = app E (fun k => F.ρ (j k)) (reals F E z) := by
    obtain ⟨z', m', adic, real⟩ := F.flat far far' (fun _ => trivial) (fun k => abs_le.2 ⟨by linarith [low k], high k⟩) E z m
    exact ⟨z', m', by simpa only [fun k => (range k _ (hj k)).2] using adic, funext real⟩
  obtain ⟨W, sharp, part⟩ := F.exists_part (c := fun k n => p k n) far' mild
  have := sharp.1
  have injW : Injects levels (P := fun _ => G.points) (atDepth G δ) F.adic W := fun E z m e => by
    obtain ⟨z', m', adic, real⟩ := flat E z ((part E).1 m)
    obtain rfl := inj E z' m' (by simp [adic, e])
    have := app_app E (reals F E z) (tame (g := fun k => (j k)⁻¹) fun k => by simp; linarith [low k]) (tame high)
    simp only [← real, map_zero, fun k => (sw k).inv _ (hj k), one_app] at this
    exact exact E z e (congrFun this.symm)
  have key := F.lifts (c := fun k n => p k n) obeys far far' inj sharp injW (fun E => (part E).1) Φ mass 2
    (fun k φ m => have r := range k φ m
      ⟨r.1, by simp [r.2, (range k _ (hj k)).2], by simp [abs_le]; constructor <;> linarith [r.1.1, r.1.2, low k, high k]⟩) mild
    (fun φ hφ E z m => (forms_eq_zero F E (fun k => p k * F.ρ ((.central (l k) * φ k)⁻¹ * (.central (l k) * j k))) z).2 <| by
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left, fun k => (sw k).even _ (hφ k) _ (hj k)]
      rw [← app_app E _ (tame fun k => by simp; linarith [high k, (range k _ (hφ k)).1.1]) mild,
        (forms_eq_zero F E p z).1 ((part E).2.1 z m), map_zero]) E
  rw [← F.dim_eq far' E, ← (part E).2.2, add_le_add_iff_right]
  refine E.dim_le_of_injOn _ _ ((E.map fun k => .id _ + ε • F.act (c k) k).comp (E.map F.adic)) (fun z _ => ⟨_, rfl⟩) fun z m e => ?_
  obtain ⟨z₁, m₁, kills, adic₁⟩ := key z m
  obtain ⟨z₂, m₂, adic₂, real⟩ := flat E z ((part E).1 m)
  have zsmul x : E.map (fun k => ε • F.act (c k) k) x = ε • E.map (fun k => F.act (c k) k) x := map_zsmul (E.eval x) ε _
  have sum : z₁ + ε • z₂ = 0 := inj E _ (add_mem m₁ (zsmul_mem m₂ ε)) (by simpa [adic₁, adic₂, zsmul] using e)
  have kills₂ : app E p' (reals F E z₂) = 0 := by
    simp only [real, app_app E _ mild' (tame high), fun k => (sw k).odd _ (hj k)]
    rw [← app_app E _ (tame high) mild, (forms_eq_zero F E p z).1 ((part E).2.1 z m), map_zero]
  have kills₁ : app E p' (reals F E z₁) = 0 := by simp only [eq_neg_of_add_eq_zero_left sum, map_neg, map_zsmul, kills₂, smul_zero, neg_zero]
  have := app_add E (reals F E z₁) mild mild'
  simp only [(forms_eq_zero F E p z₁).1 kills, kills₁, fun k => (sw k).add, one_app, add_zero] at this
  exact injW E z m (by rw [← adic₁, inj' E z₁ m₁ ((coords_eq_zero F E _).2 this.symm), map_zero])

theorem le_two_mul_rank : Nat.card F.ι * (E.entropy fun k => RealDigits (M k)) ≤ 2 * E.rank (E.map fun k => .id _ + ε • F.act (c k) k) := by
  have h := half_le_rank exact obeys far inj inj' ne mass range sw mild mild' ε E
  have h' := half_le_rank exact obeys far inj inj' ne mass range (fun k => (sw k).symm) mild' mild ε E
  have mem (p : ℕ → Matrix F.ι F.ι ℂ) z : z ∈ ⨅ n, (F.form E fun k => p k n).ker ↔ app E p (reals F E z) = 0 :=
    AddSubgroup.mem_iInf.trans (forms_eq_zero F E p z)
  have span : (⨅ n, (F.form E fun k => p k n).ker) ⊔ ⨅ n, (F.form E fun k => p' k n).ker = ⊤ := eq_top_iff.2 fun z _ => by
    obtain ⟨z', -, e⟩ := F.exists_coord E far inj' (app E p' (reals F E z))
    have e : reals F E z' = app E p' (reals F E z) := funext e
    have sum := app_add E (reals F E z) mild mild'
    simp only [fun k => (sw k).add, one_app, ← e] at sum
    refine AddSubgroup.mem_sup.2 ⟨z', (mem ..).2 ?_, z - z', (mem ..).2 ?_, by simp⟩
    · simp only [e, app_app E _ mild mild', fun k => (sw k).mul, zero_app]
    · rw [map_sub, ← eq_sub_of_add_eq sum]
      simp only [app_app E _ mild' mild, fun k => (sw k).symm.mul, zero_app]
  have below (p : ℕ → Matrix F.ι F.ι ℂ) : (E.map F.coords).ker ≤ ⨅ n, (F.form E fun k => p k n).ker :=
    fun z m => (mem ..).2 (by rw [(coords_eq_zero F E z).1 m, map_zero])
  have sum := E.dim_sup_add_dim_inf (⨅ n, (F.form E fun k => p k n).ker) (⨅ n, (F.form E fun k => p' k n).ker)
  rw [span, E.dim_top] at sum
  have rank : E.rank (E.map F.coords) ≤ _ := (E.dim_le _).trans (E.entropy_pi ..).le
  linarith [E.dim_mono (le_inf (below p) (below p')), E.rank_add_dim_ker (E.map F.coords)]

end FontaineMazurTheory.Local.Infinity.Sign

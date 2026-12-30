import Gln.Reciprocity.FontaineMazur.Local.Infinity.MaximumPrinciple
import Gln.Reciprocity.FontaineMazur.Local.Infinity.RealDigits

noncomputable section

open MeasureTheory Set Real FontaineMazurTheory.Fine FontaineMazurTheory.Fine.Scale
open FontaineMazurTheory.Local.Lattice (levels RealDigits)
open scoped Matrix

namespace FontaineMazurTheory.Local.Infinity

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {M : ℕ → ℕ} [∀ k, NeZero (M k)] {H : Subgroup Gal(Ω/ℚ)}

abbrev Model (β : ℕ → G.points.Pairing) := Elements levels (P := fun _ => G.points) β

variable (G) in
abbrev atDepth (δ : ℕ → Λ) (k : ℕ) : G.points.Pairing := G.pairingAt (δ k)

variable (T M H) in
structure Family where
  ι : Type
  [fintype : Fintype ι]
  ρ : Pt K → Matrix ι ι ℂ
  bound : ∀ R i j, ∃ C, ∀ g : Pt K, T.gal g.sheet ∈ H → g.u ≤ R → ‖ρ g i j‖ ≤ C
  V : ℕ → Type
  A : ℕ → Type
  [groupV : ∀ k, AddCommGroup (V k)]
  [groupA : ∀ k, AddCommGroup (A k)]
  [finiteV : ∀ k, Finite (V k)]
  [moderateV : levels.Moderate V]
  [moderate_lattice : levels.Moderate A]
  [primes : BoundedPrimes V]
  adic : ∀ k, V k →+ A k
  coord : ι → ∀ k, V k →+ RealDigits (M k)
  act : Gal(Ω/ℚ) → ∀ k, A k →+ A k
  act_one : ∀ k, act 1 k = .id _
  onto : ∀ {β : ℕ → G.points.Pairing} (E : Model β) a, ∃ z, E.map adic z = a ∧ ∀ i, E.map (coord i) z = 0
  level : ℕ → Level Ω
  start : ℕ → ℝ
  point : ∀ k, Pt K → G.points.Point (V k)
  regular : T.IsRegularFamily level (fun k => M k) point
  sharp : ∀ {x : ℕ → Pt K}, (∀ k, start k ≤ (x k).u) → levels.IsSharp (P := fun _ => G.points) fun k => point k (x k)
  dim_eq : ∀ {x : ℕ → Pt K}, (∀ k, start k ≤ (x k).u) → ∀ {β : ℕ → G.points.Pairing} [∀ k, (β k).IsLocal] (E : Model β),
    E.dim (E.group fun k => point k (x k)) = Nat.card ι * E.entropy fun k => RealDigits (M k)
  flat : ∀ {x g : ℕ → Pt K} {C : ℝ}, (∀ k, start k ≤ (x k).u) → (∀ k, start k ≤ (x k * g k).u) → (∀ k, T.gal (g k).sheet ∈ H) →
    (∀ k, |(g k).u| ≤ C) → ∀ {β : ℕ → G.points.Pairing} [∀ k, (β k).IsLocal] (E : Model β), ∀ z ∈ E.group fun k => point k (x k * g k),
    ∃ z' ∈ E.group fun k => point k (x k), E.map adic z' = E.map (fun k => act (T.gal (g k).sheet) k) (E.map adic z) ∧
      ∀ i, E.map (coord i) z' = comb E (fun k => ρ (g k) i) fun j => E.map (coord j) z
  misses : ∀ {x : ℕ → Pt K} {δ}, (∀ k, start k ≤ (x k).u) → Deep δ (fun k => (x k).u) → ∀ E : Model (atDepth G δ),
    ∀ z ∈ E.group fun k => point k (x k), (E.map adic z = 0 ∨ ∀ i, E.map (coord i) z = 0) → z = 0

theorem injects_sum {I : Type} {S : Scale I} {P : I → Traces.Points} {β : ∀ i, (P i).Pairing} {V V' A A' : I → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Finite (V i)] [∀ i, AddCommGroup (V' i)] [∀ i, Finite (V' i)] [∀ i, AddCommGroup (A i)]
    [∀ i, AddCommGroup (A' i)] {f : ∀ i, V i →+ A i} {f' : ∀ i, V' i →+ A' i} {Z Z'} (h : S.IsCrudeSubgroup₂ Z) (h' : S.IsCrudeSubgroup₂ Z') :
    Injects S β (fun i => (f i).prodMap (f' i)) (fun i => (P i).sum (Z i) (Z' i)) ↔ Injects S β f Z ∧ Injects S β f' Z' :=
  ⟨fun k => ⟨fun E z m e => by simpa [m, e] using k E (E.pair z 0), fun E z m e => by simpa [m, e] using k E (E.pair 0 z)⟩,
    fun ⟨k, k'⟩ E => E.forall_pair.2 fun z z' => by simpa using fun m m' e e' => And.intro (k E z m e) (k' E z' m' e')⟩

namespace Family

attribute [instance] fintype groupV groupA finiteV moderateV moderate_lattice primes

variable (F : Family T M H) {β : ℕ → G.points.Pairing} (E : Model β) {x : ℕ → Pt K} {δ : ℕ → Λ} {l R a q : ℕ → ℝ} {κ : ℕ → Measure (Pt K)}

abbrev IsFar (x : ℕ → Pt K) : Prop := ∀ k, F.start k ≤ (x k).u

abbrev box (x : ℕ → Pt K) : ∀ k, G.points.Point (F.V k) := fun k => F.point k (x k)

def coords (k : ℕ) : F.V k →+ F.ι → RealDigits (M k) := .mk' (fun z i => F.coord i k z) fun _ _ => funext (by simp)

@[simp] theorem proj_coords (i z) : E.proj i (E.map F.coords z) = E.map (F.coord i) z := E.proj_map _ (fun _ _ => rfl) z

def form (c : ℕ → F.ι → ℂ) : E.El F.V →+ E.El fun k => RealDigits (M k) := ∑ j, (times E fun k => c k j).comp (E.map (F.coord j))

theorem form_apply (c z) : F.form E c z = comb E c fun j => E.map (F.coord j) z := by simp [form, comb]

structure IsWider (q : ℕ → ℝ) (x : ℕ → Pt K) (Z : ∀ k, G.points.Point (F.V k)) : Prop where
  levelsIsCrude : levels.IsCrudeSubgroup₂ (P := fun _ => G.points) Z
  injects : ∀ {δ}, Deep δ (fun k => (x k).u) → Injects levels (P := fun _ => G.points) (atDepth G δ) F.adic Z
  le : ∀ {β : ℕ → G.points.Pairing} [∀ k, (β k).IsLocal] (E : Model β), E.group (F.box fun k => x k * .central (q k)) ≤ E.group Z
  scaled : ∀ {β : ℕ → G.points.Pairing} [∀ k, (β k).IsLocal] (E : Model β), ∀ z ∈ E.group (F.box x), ∃ z' ∈ E.group Z, E.map F.adic z' = E.map F.adic z ∧
    ∀ i, E.map (F.coord i) z' = comb E (fun k => F.ρ (.central (-q k)) i) fun j => E.map (F.coord j) z

def IsNested (q : ℕ → ℝ) : Prop := ∀ x, F.IsFar x → ∃ Z, F.IsWider q x Z

theorem isMild {g : ℕ → Pt K} {C : ℝ} (mem : ∀ k, T.gal (g k).sheet ∈ H) (le : ∀ k, (g k).u ≤ C) (i j) :
    IsMild levels fun k => F.ρ (g k) i j := let ⟨_, h⟩ := F.bound C i j; isMild_of_le fun k => h _ (mem k) (le k)

theorem injects_adic (far : F.IsFar x) (deep : Deep δ fun k => (x k).u) :
    Injects levels (P := fun _ => G.points) (atDepth G δ) F.adic (F.box x) := fun E z m e => F.misses far deep E z m (.inl e)

theorem injects_coords (far : F.IsFar x) (deep : Deep δ fun k => (x k).u) :
    Injects levels (P := fun _ => G.points) (atDepth G δ) F.coords (F.box x) :=
  fun E z m e => F.misses far deep E z m (.inr fun i => by rw [← proj_coords, e, map_zero])

variable [levels.Moderate fun k => ZMod (M k)]

instance (c) : E.IsDefHom (F.form E c) := by unfold form; infer_instance

theorem exists_coord [∀ k, (β k).IsLocal] (far : F.IsFar x) (inj : Injects levels (P := fun _ => G.points) β F.coords (F.box x))
    (r : F.ι → E.El fun k => RealDigits (M k)) : ∃ z ∈ E.group (F.box x), ∀ i, E.map (F.coord i) z = r i := by
  have := (F.sharp far).1
  obtain ⟨z, m, e⟩ := E.surjOn_of_injOn (E.group (F.box x)) ⊤ (E.map F.coords) (by simp) (inj E)
    (by rw [F.dim_eq far, E.dim_top, E.entropy_pi]) (E.tuple r) trivial
  exact ⟨z, m, fun i => by rw [← proj_coords, e, E.proj_tuple]⟩

variable [BoundedPrimes fun k => ZMod (M k)] {N : Type} [Fintype N] {c : ℕ → N → F.ι → ℂ}

theorem exists_part (far : F.IsFar x) (mild : ∀ n j, IsMild levels (c · n j)) :
    ∃ W, levels.IsSharp (P := fun _ => G.points) W ∧ ∀ {β : ℕ → G.points.Pairing} [∀ k, (β k).IsLocal] (E : Model β), E.group W ≤ E.group (F.box x) ∧
      (∀ z ∈ E.group W, ∀ n, F.form E (c · n) z = 0) ∧
      E.dim (E.group W) + E.entropy F.V = E.dim (E.group (F.box x)) + E.dim (⨅ n, (F.form E (c · n)).ker) := by
  obtain ⟨ξ, sharp, mem⟩ := exists_solutions (fun _ => G.points) F.coord mild
  have := sharp.1; have := (F.sharp far).1
  have deep : Deep (fun k => (exp (x k).u / log 2) • T.primes 2) fun k => (x k).u := small_of_nonpos fun k => by
    rw [size_smul, T.primes.size_eq Nat.prime_two, Nat.cast_two, div_mul_cancel₀ _ (by positivity), log_exp, sub_self]
  have meet := isMeet (F.sharp far) sharp fun E => eq_top_iff.2 fun z _ => by
    obtain ⟨z', m, e⟩ := F.exists_coord E far (F.injects_coords far deep).generic fun i => E.map (F.coord i) z
    exact AddSubgroup.mem_sup.2 ⟨z', m, z - z', (mem E _).2 (by simp [e]), by simp⟩
  refine ⟨_, meet.sharp, fun E => ⟨E.group_mono meet.left, fun z m => ?_, (meet.dim_eq E).trans ?_⟩⟩
  · simpa only [form_apply] using (mem E z).1 (E.group_mono meet.right m)
  · congr 2; ext z; simp [mem E, form_apply]

theorem lifts (obeys : Obeys F.point κ δ l R a) (far : F.IsFar fun k => .central (l k)) (far' : F.IsFar x)
    (inj : Injects levels (P := fun _ => G.points) (atDepth G δ) F.adic (F.box fun k => .central (l k))) {W}
    (sharp : levels.IsSharp (P := fun _ => G.points) W) (injW : Injects levels (P := fun _ => G.points) (atDepth G δ) F.adic W)
    (le : ∀ E : Generic levels fun _ => G.points, E.group W ≤ E.group (F.box x)) (Φ : ℕ → Set (Pt K))
    (mass : ∀ k, .ofReal (a k) ≤ κ k (Φ k)) (C : ℝ)
    (range : ∀ k, ∀ φ ∈ Φ k, φ.u ∈ Icc 1 (R k) ∧ T.gal φ.sheet = T.gal (x k).sheet ∧ |(x k).u - (l k + φ.u)| ≤ C)
    (mild : ∀ n j, IsMild levels (c · n j))
    (vanish : ∀ φ : ℕ → Pt K, (∀ k, φ k ∈ Φ k) → ∀ E : Generic levels fun _ => G.points, ∀ z ∈ E.group W, ∀ n,
      F.form E (fun k => c k n ᵥ* F.ρ ((.central (l k) * φ k)⁻¹ * x k)) z = 0) (E : Model (atDepth G δ)) :
    ∀ z ∈ E.group W, ∃ z' ∈ E.group (F.box fun k => .central (l k)), (∀ n, F.form E (c · n) z' = 0) ∧ E.map F.adic z' = E.map F.adic z := by
  obtain ⟨ξ, sξ, mem⟩ := exists_solutions (fun _ => G.points) F.coord mild
  have := (F.sharp far).1
  simp only [form_apply, ← mem E]
  refine (obeys Φ (fun k φ m => (range k φ m).1) mass).lifts inj sharp injW sξ (fun E => eq_top_iff.2 fun z _ => ?_) ?_ E
  · obtain ⟨z', e, zero⟩ := F.onto E (E.map F.adic z)
    exact AddSubgroup.mem_sup.2 ⟨z - z', by simp [e], z', (mem E _).2 (by simp [zero]), by simp⟩
  rintro _ ⟨φ, hφ, rfl⟩
  have r k := range k _ (hφ k)
  have source : F.IsFar fun k => .central (l k) * φ k := fun k => (far k).trans (le_add_of_nonneg_right (zero_le_one.trans (r k).1.1))
  have one k : T.gal ((.central (l k) * φ k)⁻¹ * x k).sheet = 1 := by simp [(r k).2.1]
  have inH k := (one k).symm ▸ H.one_mem
  have near k : |((.central (l k) * φ k)⁻¹ * x k).u| ≤ C := (congrArg _ (neg_add_eq_sub ..)).trans_le (r k).2.2
  refine ⟨(F.sharp source).1, fun E z m => ?_⟩
  obtain ⟨z', m', adic, real⟩ := F.flat source (by simpa only [mul_inv_cancel_left]) inH near E z (by simpa only [mul_inv_cancel_left] using le E m)
  refine ⟨z', m', (mem E _).2 fun n => ?_, by simpa only [one, F.act_one, E.id_map] using adic⟩
  simp only [real]
  exact (comb_comb E _ (mild n) (F.isMild inH fun k => le_of_abs_le (near k))).trans ((F.form_apply ..).symm.trans (vanish φ hφ E z m n))

theorem IsWider.exists_coord {F : Family T M H} {Z} (wide : F.IsWider q (fun k => .central (l k)) Z) (obeys : Obeys F.point κ δ l R a)
    (far : F.IsFar fun k => .central (l k)) (pos : ∀ k, 0 ≤ q k) (room : ∀ k, q k + 2 ≤ R k)
    (mass : ∀ k, .ofReal (a k) ≤ κ k {φ | φ.u ∈ Icc (q k + 1) (q k + 1 + 1) ∧ T.gal φ.sheet = 1})
    (injZ : Injects levels (P := fun _ => G.points) (atDepth G δ) F.adic Z)
    (inj : Injects levels (P := fun _ => G.points) (atDepth G δ) F.adic (F.box fun k => .central (l k)))
    (inj' : Injects levels (P := fun _ => G.points) (atDepth G δ) F.coords (F.box fun k => .central (l k)))
    (E : Model (atDepth G δ)) (r : F.ι → E.El fun k => RealDigits (M k)) :
    ∃ z ∈ E.group (F.box fun k => .central (l k) * .central (q k)), ∀ i, E.map (F.coord i) z = comb E (fun k => F.ρ (.central (-q k)) i) r := by
  have far' : F.IsFar fun k => .central (l k) * .central (q k) := fun k => (far k).trans (le_add_of_nonneg_right (pos k))
  have := (F.sharp far).1; have := (F.sharp far').1
  have injW := injZ.mono wide.le
  have key := F.lifts (N := Empty) (c := 0) obeys far far' inj (F.sharp far') injW (fun _ => le_rfl) _ mass 2
    (fun k φ ⟨⟨a, b⟩, one⟩ => ⟨⟨by linarith [pos k], by linarith [room k]⟩, by simpa using one, by simp [abs_le]; constructor <;> linarith⟩)
    nofun (by simp) E
  obtain ⟨z₀, m₀, e₀⟩ := F.exists_coord E far inj' r
  obtain ⟨z, m, e⟩ := E.surjOn_of_injOn _ ((E.group (F.box fun k => .central (l k))).map (E.map F.adic)) (E.map F.adic)
    (fun z m => let ⟨z', m', _, e⟩ := key z m; ⟨z', m', e⟩) (injW E)
    ((E.dim_map_le ..).trans ((F.dim_eq far E).trans (F.dim_eq far' E).symm).le) _ ⟨z₀, m₀, rfl⟩
  obtain ⟨z', m', adic, real⟩ := wide.scaled E z₀ m₀
  obtain rfl := injZ.eq (wide.le E m) m' (e.trans adic.symm)
  exact ⟨z, m, by simpa only [e₀] using real⟩

end Family

end FontaineMazurTheory.Local.Infinity

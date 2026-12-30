import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.ArtinReciprocity
import Gln.GaussianModel.RankTwo.Automorphic.Covers.WeilGroup.InducedFunctions

noncomputable section
namespace Automorphic.Tower
open GaussianFoundations GaussianFoundations.Integers Filter Topology RayClassTheory MulAction Finset
open Maass.Legs hiding Splits
variable {F : Type} [Field F] [NumberField F] {p q : Nat.Primes} {𝔭 : Place F}

def degree (𝔭 : Place F) : ℕ := ArithmeticFunction.cardFactors (pnorm 𝔭)

theorem degree_pos (𝔭 : Place F) : 0 < degree 𝔭 := ArithmeticFunction.cardFactors_pos_iff_one_lt.2 (Ideles.one_lt_pnorm 𝔭)

theorem pnorm_eq_pow (m : 𝔭 ∈ primesAbove F p) : pnorm 𝔭 = p.1 ^ degree 𝔭 := by
  obtain ⟨f, -, -, e⟩ := exists_pnorm_eq_pow (mem_primesAbove.1 m)
  rw [degree, e, ArithmeticFunction.cardFactors_apply_prime_pow p.2]

theorem pnorm_pow_eq {j k : ℕ} (pos : 0 < j) : pnorm 𝔭 ^ k = p.1 ^ j ↔ 𝔭 ∈ primesAbove F p ∧ degree 𝔭 * k = j := by
  refine ⟨fun e => ?_, fun h => by rw [pnorm_eq_pow h.1, ← pow_mul, h.2]⟩
  obtain ⟨q, m⟩ := exists_mem_primesAbove 𝔭
  rw [pnorm_eq_pow m, ← pow_mul] at e
  obtain rfl : p = q := Subtype.ext (eq_of_prime_pow_eq p.2.prime q.2.prime pos e.symm)
  exact ⟨m, Nat.pow_right_injective p.2.two_le e⟩

theorem localSum_eq (g : Place F → ℕ → ℂ) {j : ℕ} (pos : 0 < j) :
    localSum g (p.1 ^ j) = Real.log p * ∑ 𝔭 ∈ primesAbove F p, if degree 𝔭 ∣ j then degree 𝔭 * g 𝔭 (j / degree 𝔭) else 0 := by
  rw [localSum, sum_sigma', ← sum_filter, mul_sum, eq_comm]
  have mem {x : Σ _ : Place F, ℕ} {s t} (m : x ∈ Finset.sigma s fun v => {k ∈ t | pnorm v ^ k = p.1 ^ j}) := (pnorm_pow_eq pos).1 (mem_filter.1 (mem_sigma.1 m).2).2
  refine sum_nbij' (fun 𝔭 => ⟨𝔭, j / degree 𝔭⟩) (·.1) (fun 𝔭 m => ?_) (fun x m => mem_filter.2 ⟨(mem m).1, _, (mem m).2.symm⟩) (fun _ _ => rfl)
    (fun x m => by simp [← (mem m).2, degree_pos]) fun 𝔭 m => by simp only [pnorm_eq_pow (mem_filter.1 m).1, Nat.cast_pow, Real.log_pow]; push_cast; ring
  obtain ⟨m, d⟩ := mem_filter.1 m
  have e := (pnorm_pow_eq pos).2 ⟨m, Nat.mul_div_cancel' d⟩
  have k := Nat.div_pos (Nat.le_of_dvd pos d) (degree_pos 𝔭)
  exact mem_sigma.2 ⟨mem_primes.2 (Nat.cast_le.2 (e ▸ Nat.le_self_pow k.ne' _)), mem_filter.2 ⟨mem_Icc.2 ⟨k, e ▸ (Nat.lt_pow_self (Ideles.one_lt_pnorm 𝔭)).le⟩, e⟩⟩

theorem exists_diagonal {α : Type} [Countable α] {X : α → Type} [∀ a, Nonempty (X a)] (R : ℕ → ∀ a, X a → Prop)
    (h : ∀ k, ∀ᶠ a in cofinite, ∃ x, ∀ j < k, R j a x) : ∃ x : ∀ a, X a, ∀ k, ∀ᶠ a in cofinite, R k a (x a) := by
  classical
  obtain ⟨e, inj⟩ := Countable.exists_injective_nat α
  choose x spec using fun a => Nat.findGreatest_spec (P := fun k => ∃ x, ∀ j < k, R j a x) (e a).zero_le (by simp)
  refine ⟨x, fun k => ?_⟩
  filter_upwards [h (k + 1), (Nat.cofinite_eq_atTop ▸ inj.tendsto_cofinite).eventually_gt_atTop k] with a h l using spec a k (Nat.le_findGreatest l h)

variable {Y : Flow} {G : Subgroup Y} (o : IsOpen (G : Set Y))
include o

theorem exists_through {H : Type} [Group H] [TopologicalSpace H] (ρ : G →ₜ* H) (lie : Galois.NoSmallSubgroups H) :
    ∃ V ∈ 𝓝 (1 : Y), ∀ {Z : Type} [Group Z] (π : Y →* Z), (∀ g, π g = 1 → g ∈ V) → Through π ρ := by
  obtain ⟨V, v, small⟩ := lie
  refine ⟨_, o.isOpenMap_subtype_val.image_mem_nhds ((map_continuous ρ).tendsto' 1 1 (map_one ρ) v), fun π ker w u e => ?_⟩
  obtain ⟨u, rfl⟩ := mul_left_surjective w.1 u
  replace e : π u = 1 := by simpa using e
  obtain ⟨(u : G), -, rfl⟩ := ker u e
  have : ρ u = 1 := (small ((π.ker.subgroupOf _).map ρ.1) (by rintro _ ⟨w, k, rfl⟩; exact Subtype.val_injective.mem_set_image.1 (ker w k))).le ⟨u, e, rfl⟩
  exact ⟨(w * u).2, (map_mul ρ w u).trans (by rw [this, mul_one])⟩

variable {L : Lin} [World L] [Sheaves L] [Places L] [HasCopies L] {Θ : Integers.Theta L} {div : Place F → L.Div} {K : Cover Θ Y}

variable (K) in
def Usually (Q : Nat.Primes → Y → Prop) : Prop := ∀ᶠ x in likely Θ.primes, ∀ u ∈ K.act.periods x.2, Y.pos u = Real.log x.1 → Q x.1 u

omit o [HasCopies L] in
theorem Values.pow {X : Type} {a : G → X} {c} (val : Values div K a c) : ∀ᶠ x in likely Θ.primes, ∀ 𝔭, Selects Θ.primes div x.1 x.2 𝔭 →
    ∀ u ∈ K.act.periods x.2, Y.pos u = Real.log x.1 → ∃ h : u ^ degree 𝔭 ∈ G, a ⟨_, h⟩ = c 𝔭 :=
  Eventually.mono val fun _ h 𝔭 s u per e => h 𝔭 s _ ((Square.periodGroup K _).pow_mem per _) (by simp [e, pnorm_eq_pow s.mem])

theorem exists_choice (f : Factors Θ.primes div) {X : Type} {a : G → X} {c} (val : Values div K a c) (Q : ℕ → _) (h : ∀ k, Usually K (Q k)) :
    ∃ (t : Place F → Y) (Fr : Place F → G), (∀ 𝔭, t 𝔭 ^ degree 𝔭 = Fr 𝔭) ∧ (∀ 𝔭, Y.pos (Fr 𝔭) = Real.log (pnorm 𝔭)) ∧
      ∀ k, ∀ᶠ p in cofinite, ∀ 𝔭 ∈ primesAbove F p, a (Fr 𝔭) = c 𝔭 ∧ Q k p (t 𝔭) := by
  have := countable_place (F := F)
  let T (𝔭 : Place F) := {t : Y // t ^ degree 𝔭 ∈ G ∧ Y.pos (t ^ degree 𝔭) = Real.log (pnorm 𝔭)}
  have ne 𝔭 : Nonempty (T 𝔭) := (exists_mem_primesAbove 𝔭).elim fun p m => ⟨Y.real (Real.log p), pow_mem (real_mem o _) _, by simp [pnorm_eq_pow m]⟩
  obtain ⟨t, k⟩ := exists_diagonal (X := T) (fun k 𝔭 t => ∀ p, 𝔭 ∈ primesAbove F p → a ⟨_, t.2.1⟩ = c 𝔭 ∧ Q k p t.1) fun k => eventually_primesAbove.1 <| by
    filter_upwards [f.exists_selects (K.exists_period.and (val.pow.and ((Set.finite_Iio k).eventually_all.2 fun j _ => h j)))] with p h 𝔭 m
    obtain ⟨v, -, s, ⟨u, per, e⟩, val, all⟩ := h 𝔭 m ∅ (by simp)
    obtain ⟨mem, val⟩ := val 𝔭 s u per e
    refine ⟨⟨u, mem, by simp [e, pnorm_eq_pow m]⟩, fun j l q n => ⟨val, ?_⟩⟩
    obtain rfl : p = q := Subtype.ext (eq_of_prime_pow_eq p.2.prime q.2.prime (degree_pos 𝔭) ((pnorm_eq_pow m).symm.trans (pnorm_eq_pow n)))
    exact all j l u per e
  exact ⟨(t · |>.1), fun 𝔭 => ⟨_, (t 𝔭).2.1⟩, fun _ => rfl, (t · |>.2.2), fun j => (eventually_primesAbove.2 (k j)).mono fun p h 𝔭 m => h 𝔭 m p m⟩

theorem cycles_le_card_primesAbove {M : Cover Θ (.prod Motives.GalQ)} (true : Motives.TrueFrobenius M) (le : M.field ≤ K.field)
    (h : Usually K fun p u => Nat.card (Ones F p) ≤ fixed (toPermHom Y (Y ⧸ G) u)) :
    Usually K fun p u => cycles (toPermHom Y (Y ⧸ G) u) ≤ Nat.card (primesAbove F p) := by
  obtain ⟨f, r⟩ := exists_restricts K M le
  have := finiteIndex o
  let α : Y →* _ := (embPerm F).comp ((Flow.snd Motives.GalQ).comp f).1
  have both : Usually K fun p u => fixed (α u) ≤ Nat.card (Ones F p) ∧ cycles (α u) ≤ Nat.card (primesAbove F p) := by
    filter_upwards [true _ ((isOpen_ker_embPerm F).mem_nhds (one_mem _)), tendsto_fst_likely.eventually ((fixed_embPerm_le F).and (cycles_embPerm_le F))]
      with x ⟨σ, frob, near⟩ le u per p
    rw [show α u = _ from (embPerm F).eq_iff.2 (near _ (r.periods per) ((r.pos_eq u).trans p))]
    exact ⟨le.1 σ frob, le.2 σ frob⟩
  have eq := fixed_eq_of_most K α _ ((isOpen_ker_embPerm F).preimage ((Flow.snd Motives.GalQ).comp f).2) (isOpen_ker o) (exists_smul_eq Y)
    (((Eventually.and both h).filter_mono most_le_likely).mono fun x h u per p => (h.1 u per p).1.trans (h.2 u per p))
  exact Eventually.mono both fun x h u per p => (cycles_eq fun j => by simpa only [map_zpow] using eq (u ^ j)).ge.trans (h u per p).2

end Automorphic.Tower

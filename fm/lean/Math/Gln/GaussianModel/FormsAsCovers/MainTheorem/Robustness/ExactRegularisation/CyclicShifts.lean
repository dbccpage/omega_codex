import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.RelationOnProducts
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.CornerRelations

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory Finset RamanujanBound RamanujanBound.Axes QuaternionForms
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Gauged R] {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq κ] {M : ι → GrMod 𝒜 (ModuleCat.{0} R)} {n : ℕ}
  {γ γ' : G → ℝ≥0∞} {ω : G → G → B → ℝ≥0∞} {g e : G} {w v : κ → B}
local notation "ℓ" => Gauged.gauge (R := R)
local notation "Φ" => κ → Fin (n + 1)

variable (M n γ ω g w v) in
def Nearly : Prop := ∃ (e : κ → G) (y ν : κ → Subring.center B), (∀ k, ((y k).1 ∈ 𝒜 (e k) ∧ (ν k).1 ∈ 𝒜 (e k)) ∧ w k ∈ 𝒜 g ∧ v k ∈ 𝒜 g ∧ ν k * w k = y k * v k) ∧
  ∀ j : κ → ℕ, (∀ k, j k ≤ n) → letI d := ∑ k, j k • e k
    (∀ a, spill M a (a + d) (∏ k, y k ^ j k).1 + 2 * spill M a (a + d) (∏ k, ν k ^ j k).1 ≤ γ a) ∧ ∀ c a σ, spill M (c + d) (a + d) σ ≤ ω c a σ

theorem sum_last (k : κ) (x : ℝ≥0∞) : ∑ j : Φ, (if j k = .last n then x else 0) = Fintype.card Φ * (x / (n + 1)) := by
  rw [← mul_div_assoc, ENNReal.eq_div_iff (by simp) (by simp)]
  trans ∑ m, ∑ j : Φ, if j k = m then x else 0
  · rw [sum_congr rfl fun m _ => Fintype.sum_equiv (.addRight (Pi.single k (.last n - m))) _ (fun j : Φ => if j k = .last n then x else 0) fun j =>
      if_congr (by simp [← eq_sub_iff_add_eq]) rfl rfl, sum_const]; simp
  · rw [sum_comm]; simp

set_option maxHeartbeats 1000000 in
theorem Nearly.exists_turn (h : Nearly M n γ ω g w v) (T : Rel M) {E : Φ → Φ → B} (units : AreUnits E) (zero : ∀ i j, E i j ∈ 𝒜 0) (keeps : ∀ a i j, defect T a a (E i j) = 0) :
    ∃ U : Rel M, (∀ i a, projectionDefect ℓ i (U a) ≤ projectionDefect ℓ i (T a) + γ a) ∧
      (∀ c a b {σ q}, (∀ i j, Commute (E i j) σ ∧ Commute (E i j) q) → ratio U c a b σ q ≤ ratio T c a b σ q + 4 * ω c a σ) ∧
      ∀ (φ : B → B) a k, (∀ s ∈ 𝒜 g, φ s ∈ 𝒜 g) → (∀ (z : Subring.center B) s, φ (z * s) = z * φ s) → (∀ i j, Commute (E i j) (φ (w k))) →
        defect U a (a + g) (φ (w k) * cycle E (Pi.single k 1)) ≤ defect T a (a + g) (φ (v k)) + ℓ (⊤ : Submodule R (∀ i, (M i).obj a)) ⊥ / (n + 1) := by
  obtain ⟨e, y, ν, mem, near⟩ := h
  obtain ⟨T₀, rifts, same, stable⟩ : ∃ U : Rel M, (∀ i a, projectionDefect ℓ i (U a) ≤ projectionDefect ℓ i (T a)) ∧ ratio U = ratio T ∧ ∀ a i j, U a ≤ (U a).comap (tot M a a (E i j)) :=
    ⟨(Gauge.closure ℓ <| T ·), fun _ _ => isoDefect_closure_le .., by ext; exact ratio_closure T, fun a i j => by
      rw [← Gauge.closure_comap, Gauge.le_closure_iff, Gauge.closure_left]; exact (mapsToDefect_eq_comap ℓ).symm.trans (keeps a i j)⟩
  let d (j : Φ) := ∑ k, (j k).1 • e k; let pw (y : κ → Subring.center B) (j : Φ) := ∏ k, y k ^ (j k).1
  have deg {y : κ → Subring.center B} (m : ∀ k, (y k).1 ∈ 𝒜 (e k)) j : (pw y j).1 ∈ 𝒜 (d j) := by
    unfold pw d
    induction (univ : Finset κ) using Finset.induction with
    | empty => exact SetLike.one_mem_graded 𝒜
    | insert k s h ih => rw [prod_insert h, sum_insert h]; exact SetLike.mul_mem_graded (SetLike.pow_mem_graded _ (m k)) ih
  let f y j i : M i ⟶ (M i).twist (d j) := (toTwistF _ _ (pw y j) (d j)).app (M i)
  let X (j : Φ) : Rel M := (T₀.map (f y j)).comap (f ν j)
  have mul {a b c s g} (m : s ∈ 𝒜 g) t x (e : a + g = b) : tot M b c t (tot M a b s x) = tot M a c (t * s) x := funext fun i => act_act m t (x i) e
  have swap {a b s i j} (c : Commute (E i j) s) x : tot M a b s (tot M a a (E i j) x) = tot M b b (E i j) (tot M a b s x) :=
    (mul (zero i j) s x (add_zero a)).trans (c.eq ▸ funext fun k => congr($((M k).act_comp' (b := b) (c := b) (by simpa using zero i j) a s) (x k)).symm)
  have row {V : Type} [AddCommGroup V] [Module R V] (ρ : B →+ Module.End R V) (one : ρ 1 = 1) (h : ∀ i j s, ρ s * ρ (E i j) = ρ (s * E i j)) : AreUnits (ρ <| E · ·) :=
    ⟨by simp [h, units.mul, apply_ite ρ], by rw [← map_sum, units.sum, one]⟩
  let ρ a : B →+ Module.End R (∀ i, (M i).obj a) := .mk' (tot M a a) fun _ _ => LinearMap.ext fun _ => funext fun _ => by simp [tot]
  have all a : AreUnits (tot M a a <| E · ·) := row (ρ a) tot_one fun i j s => (tot_mul (by simpa using zero i j)).symm
  have st a : AreStable (tot M a a <| E · ·) (X · a) := fun i j k x ⟨t, m, h⟩ => ⟨_, stable a i j m,
    (swap (Subring.mem_center_iff.1 (pw y k).2 _) t).trans ((congrArg _ h).trans (swap (Subring.mem_center_iff.1 (pw ν k).2 _) x).symm)⟩
  have mean {x y : ℝ≥0∞} {z : Φ → ℝ≥0∞} (p : Fintype.card Φ * x ≤ ∑ j, z j) (q : ∑ j, z j ≤ Fintype.card Φ * y) : x ≤ y :=
    (ENNReal.mul_le_mul_iff_right (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)).1 (p.trans q)
  have each {y : ℝ≥0∞} {z : Φ → ℝ≥0∞} (q : ∀ j, z j ≤ y) : ∑ j, z j ≤ Fintype.card Φ * y := by grw [q]; simp
  refine ⟨fun a => mix (tot M a a <| E · ·) (X · a), fun i a => mean ((all a).card_mul_mix_le_sum ℓ (f := .proj i) (row (ModuleCat.homAddEquiv.toAddMonoidHom.comp ((M i).act a a))
    congr($((M i).act_one a).hom) fun _ _ s => LinearMap.ext (act_act (zero ..) s)) (st a) fun _ _ _ => rfl) (each fun j => ?_), fun c a b σ q comm => ?_, fun φ a k graded linear comm => ?_⟩
  · refine (projectionDefect_comap_le ℓ (f := fun i => ((f ν j i).app a).hom)).trans ((add_le_add ((projectionDefect_map_le ℓ (f := fun i => ((f y j i).app a).hom)).trans (add_le_add (rifts i a)
      (single_le_sum (f := fun i => off ℓ ((f y j i).app a).hom) (by simp) (mem_univ i)))) le_rfl).trans ?_)
    rw [add_assoc, ← off_pi, ← off_pi]; exact add_le_add le_rfl ((near (j ·) fun _ => Fin.is_le _).1 a)
  · have k {a s} (h : ∀ i j, Commute (E i j) s) : AreStable (tot M c c <| E · ·) fun j => (X j a).comap (tot M c a s) :=
      fun i j k x m => (congrArg (· ∈ X k a) (swap (h i j) x)).mpr (st a i j k _ m)
    have eq {a s} (h : ∀ i j, Commute (E i j) s) : (mix (tot M a a <| E · ·) (X · a)).comap (tot M c a s) = mix (tot M c c <| E · ·) fun j => (X j a).comap (tot M c a s) := by
      ext; simp [mem_mix, swap (h ..)]
    rw [ratio, eq (comm · · |>.1), eq (comm · · |>.2), ← same]
    refine mean ((all c).gauge_le ℓ (k (comm · · |>.1)) (k (comm · · |>.2))) (each fun j => (ratio_comap ..).trans ((ratio_map ..).trans (add_le_add le_rfl ((kernelCokernelLength_le₂ _).trans ?_))))
    exact (mul_le_mul_right (add_le_add (b := ω c a σ) (by simpa using (near 0 (by simp)).2 c a σ) ((near (j ·) fun _ => Fin.is_le _).2 c a σ)) 2).trans_eq (by ring)
  rw [← ratio_one T, ← same, ratio_one]
  change ℓ (Submodule.map (tot M _ _ _) _) _ ≤ _
  rw [cycle, tot_mul (a := a) (b := a) (sum_mem fun _ _ => by simpa using zero ..), show tot M a a (∑ j, _) = cycle (tot M a a <| E · ·) _ from map_sum (ρ a) ..]
  refine mean ((all a).card_mul_map_cycle_le_sum ℓ (all _) (st a) (st _) (fun i j => swap (comm i j)) _) ?_
  rw [mul_add, ← sum_last k, ← card_univ, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  split_ifs with last
  · exact le_add_left ((Gauge.map_left ..).trans_le (Gauge.mono _ le_top bot_le))
  have val l : ((j + Pi.single k 1 : Φ) l).1 = (j l).1 + if l = k then 1 else 0 := by
    obtain rfl | h := eq_or_ne l k <;> simp [Fin.val_add_one, *]
  have next : d (j + Pi.single k 1) = d j + e k := by simp only [d, val]; simp [add_smul, sum_add_distrib]
  have step y : pw y (j + Pi.single k 1) = pw y j * y k := by simp only [pw, val]; simp only [pow_add, prod_mul_distrib]; simp
  obtain ⟨-, p, q, eq⟩ := mem k
  rw [add_zero]
  refine ((Gauge.map_left ℓ (along (f ν (j + Pi.single k 1)) _) ..).ge.trans (Gauge.mono_left _ ?_)).trans (Gauge.map_le ℓ (along (f y (j + Pi.single k 1)) _) ..)
  rintro _ ⟨_, ⟨x, ⟨t, m, h : tot M a (a + d j) (pw y j) t = tot M a (a + d j) (pw ν j) x⟩, rfl⟩, rfl⟩
  refine ⟨_, ⟨t, m, rfl⟩, (mul (graded _ q) _ t rfl).trans (.trans ?_ (mul (graded _ p) _ x rfl).symm)⟩
  have c (z : Subring.center B) (s : B) : z * s = s * z := (Subring.mem_center_iff.1 z.2 s).symm
  rw [step, step, Subring.coe_mul, Subring.coe_mul, mul_assoc, mul_assoc, ← linear (ν k), eq, linear, c (pw y j), c (pw ν j), ← mul (deg (mem · |>.1.1) j) _ t rfl,
    ← mul (deg (mem · |>.1.2) j) _ x rfl, h]

variable {𝒮 : Sites 𝒜} {F : List (Factor 𝒮.toMoves)}

theorem Fits.mono {δ δ'} (h : Fits γ δ F) (le : γ ≤ γ') (l : ∀ a b s, (∀ x, Commute s (𝒮.map^[F.length] x)) → δ' a a b 1 s ≤ δ a a b 1 s) : Fits γ' δ' F := by
  induction F with
  | nil => trivial
  | cons f F ih =>
    refine ⟨fun j i => ⟨(h.1 j i).1, fun a => (l _ _ _ fun x => ?_).trans (((h.1 j i).2 a).trans (le a))⟩, ih h.2 fun a b s c => l a b s fun x => c _⟩
    exact ((f.x j i).2 x).map (𝒮.map ^ F.length)

def Sites.turned (𝒮 : Sites 𝒜) (E : Φ → Φ → 𝒮.consts) (w : κ → B) (k : κ) : B := 𝒮.map (w k) * (cycle E (Pi.single k 1)).1

theorem Sites.turned_free (𝒮 : Sites 𝒜) (E : Φ → Φ → 𝒮.consts) {k} (m : w k ∈ 𝒜 g) (free : w k ∈ 𝒮.free) : 𝒮.turned E w k ∈ 𝒮.free :=
  let ⟨_, e⟩ := 𝒮.conj m; mul_mem (e ▸ mul_mem (mul_mem (𝒮.const_free _) free) (𝒮.const_free _)) (𝒮.const_free _)

theorem Sites.exists_spectator (𝒮 : Sites 𝒜) (μ : Type) [Fintype μ] [DecidableEq μ] [Nonempty μ] : ∃ E : μ → μ → 𝒮.consts, AreUnits E ∧ ∀ i j x, Commute (E i j).1 (𝒮.map x) := by
  obtain ⟨u⟩ := 𝒮.units μ
  obtain ⟨θ, h⟩ := 𝒮.odd (fun p : μ × μ => u (.single p.1 p.2 1))
  exact ⟨_, (areUnits_single.map u).map (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct θ)), fun i j => h (i, j)⟩

variable {E : (κ → Fin (n + 1)) → (κ → Fin (n + 1)) → 𝒮.consts} (units : AreUnits E) (odd : ∀ i j x, Commute (E i j).1 (𝒮.map x))
include units odd

theorem Generates.turned {T} (h : Generates 𝒜 r g e T w) : Generates 𝒜 r g e (𝒮.map '' T) (𝒮.turned E w) := by
  obtain ⟨Z, y, central, good, gen⟩ := h.out
  let z s (φ : Φ) := 𝒮.map s * (cycle E φ).1
  have mul s t φ ψ : z s φ * z t ψ = z (s * t) (φ + ψ) := by
    have c : Commute (cycle E φ).1 (𝒮.map t) := by simpa [cycle] using Commute.sum_left univ _ _ fun j _ => odd (j + φ) j t
    simp only [z, c.mul_mul_mul_comm, ← units.cycle_add, map_mul, Subring.coe_mul]
  have zero s : 𝒮.map s = z s 0 := by simp only [z, cycle, add_zero, units.sum]; simp
  have mem {s g} φ (m : s ∈ 𝒜 g) : z s φ ∈ 𝒜 g := add_zero g ▸ SetLike.mul_mem_graded (𝒮.mem m) (𝒮.zero _)
  refine ⟨fun k => mem _ (h.mem k), .range fun p : Z × Φ => z p.1 p.2, fun i => ⟨_, (y i, 0), rfl⟩, fun i s => ?_, ?_, ?_⟩
  · dsimp only; rw [← zero, 𝒮.fix ⟨_, Subring.mem_center_iff.2 fun s => (central i s).symm⟩]; exact central i s
  · rintro ⟨_, ⟨x, φ⟩, rfl⟩
    exact ⟨mem _ (good x).1, fun k => (mul ..).trans (.trans (by rw [(good x).2 k, add_comm]) (mul ..).symm)⟩
  rintro _ ⟨s, m, rfl⟩
  obtain ⟨⟨b, deg, eq⟩, gen⟩ := gen s m
  refine ⟨⟨(𝒮.map <| b ·), (𝒮.mem <| deg ·), by simp [← zero, ← eq]⟩, ?_⟩
  rintro ⟨_, ⟨x, φ⟩, rfl⟩
  refine (gen x).imp ?_ ?_ <;> refine fun ⟨t, eq⟩ => ⟨fun k => ⟨_, (t k, φ - Pi.single k 1), rfl⟩, (sum_congr rfl fun k _ => mul ..).trans ?_⟩ <;>
    simp only [zero s, mul, ← eq] <;> simp [z, sum_mul]

theorem Sites.Keeps.exists_adapted {T : Rel M} (keeps : 𝒮.Keeps T) (one : ∀ a, ω a a 1 = 0) (even : ∀ {c a σ}, σ ∈ 𝒜 (a - c) → ω c a (𝒮.map σ) ≤ ω c a σ)
    (uses : ∀ f ∈ F, ∃ w v : κ → B, 𝒮.Uses E (𝒮.turned E w) f ∧ Nearly M n γ ω f.g w v ∧
    ∀ a, ∑ k, (defect T a (a + f.g) (v k) + ℓ (⊤ : Submodule R (∀ i, (M i).obj a)) ⊥ / (n + 1)) ≤ γ a) : ∃ U : Rel M, (∀ i a, projectionDefect ℓ i (U a) ≤ projectionDefect ℓ i (T a) + F.length * γ a) ∧
      Fits γ (ratio U) F ∧ ∀ {c a b σ q}, σ ∈ 𝒜 (a - c) → q ∈ 𝒜 (b - c) → ratio U c a b (𝒮.map^[F.length] σ) (𝒮.map^[F.length] q) ≤ ratio T c a b σ q + F.length * (4 * ω c a σ) := by
  induction F with
  | nil => exact ⟨T, by simp, trivial, by simp⟩
  | cons f F ih =>
  obtain ⟨⟨w, v, ⟨θ, free, entry⟩, near, small⟩, rest⟩ := List.forall_mem_cons.1 uses
  obtain ⟨U, rifts, fits, old⟩ := ih rest
  let φ : B →+* B := (𝒮.map ^ F.length).comp (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct (θ.map 𝒮.consts.subtype.toMonoidHom)))
  have eq s : φ s = 𝒮.map^[F.length] (θ.1.1 * s * θ⁻¹.1.1) := rfl
  have conj {g s} (m : s ∈ 𝒜 g) : θ.1.1 * s * θ⁻¹.1.1 ∈ 𝒜 g := by simpa using SetLike.mul_mem_graded (SetLike.mul_mem_graded (𝒮.zero θ) m) (𝒮.zero θ⁻¹.1)
  have mem {g s} (m : s ∈ 𝒜 g) : φ s ∈ 𝒜 g := Function.Iterate.rec (· ∈ 𝒜 g) (conj m) (fun _ => 𝒮.mem) _
  have letter {a b s} (m : s ∈ 𝒜 (b - a)) : defect U a b (φ s) ≤ defect T a b s :=
    le_trans (by simpa [one, eq] using old (c := a) (a := a) (σ := 1) (by simpa using SetLike.one_mem_graded 𝒜) (conj m)) (keeps.conj m θ θ⁻¹.1)
  obtain ⟨V, a, b, c⟩ := near.exists_turn U ((units.map 𝒮.consts.subtype).map φ) (fun _ _ => mem (𝒮.zero _))
    fun a i j => le_zero_iff.1 ((letter (𝒮.mem_sub _ a)).trans_eq (mapsToDefect_eq_zero ℓ (keeps a _)))
  refine ⟨V, fun i x => by grw [a, rifts]; simp [add_mul, add_assoc], ⟨fun j i => ?_, fits.mono le_rfl fun x y s h => by
    simpa only [one, mul_zero, add_zero] using b x x y fun i j => ⟨.one_right _, (h _).symm⟩⟩, fun {x y z σ q} m n => ?_⟩; swap
  · have k : ω x y (𝒮.map^[F.length + 1] σ) ≤ ω x y σ :=
      (Function.Iterate.rec (fun s => s ∈ 𝒜 (y - x) ∧ ω x y s ≤ ω x y σ) ⟨m, le_rfl⟩ (fun _ h => ⟨𝒮.mem h.1, (even h.1).trans h.2⟩) _).2
    refine (b x y z fun i j => ⟨(free i j σ).map (𝒮.map ^ F.length), (free i j q).map (𝒮.map ^ F.length)⟩).trans
      ((add_le_add ((old (𝒮.mem m) (𝒮.mem n)).trans (add_le_add (keeps.even m n 1) le_rfl)) (mul_le_mul_right k 4)).trans ?_)
    grw [even m]; simp [add_mul, add_assoc]
  obtain ⟨⟨d, comm, e⟩, _, _, _, deg, -⟩ := And.intro (entry j i) near
  have graded k s (m : s ∈ 𝒜 f.g) : d k * 𝒮.map s ∈ 𝒜 f.g := zero_add f.g ▸ SetLike.mul_mem_graded (𝒮.zero _) (𝒮.mem m)
  simp only [← e, Sites.turned, ← mul_assoc (d _).1]
  refine ⟨conj (sum_mem fun k _ => add_zero f.g ▸ SetLike.mul_mem_graded (graded k _ (deg k).2.1) (𝒮.zero _)), fun x => le_trans ?_ (small x)⟩
  rw [ratio_one, ← eq, map_sum]
  refine (defect_sum ..).trans (sum_le_sum fun k _ => le_of_eq_of_le (by simp [cycle]) ((c (fun s => φ (d k * 𝒮.map s)) x k (fun s m => mem (graded k s m)) (fun z s => ?_)
    fun i j => ((comm k i j).mul_right (odd i j _)).map φ).trans (add_le_add ((letter (by simpa using graded k _ (deg k).2.2.1)).trans ?_) le_rfl)))
  · have c := Subring.mem_center_iff.1 z.2
    rw [map_mul 𝒮.map, 𝒮.fix, ← mul_assoc, c, mul_assoc, map_mul, eq z, c θ.1.1, mul_assoc z.1, ← Subring.coe_mul, θ.mul_inv, Subring.coe_one, mul_one, Function.iterate_fixed (𝒮.fix z)]
  have m : v k ∈ 𝒜 (x + f.g - x) := by simpa using (deg k).2.2.1
  exact le_trans (b := defect T x (x + f.g) (𝒮.map (v k))) (by simpa using keeps.conj (𝒮.mem m) (d k) 1) (by simpa using keeps.even (𝒮.mem_sub 1 x) m 1)

end FormsAsCovers.Summit.Robustness.Exact

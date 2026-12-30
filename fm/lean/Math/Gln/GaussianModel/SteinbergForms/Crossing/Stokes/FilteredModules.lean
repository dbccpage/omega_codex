import Gln.GaussianModel.SteinbergForms.Crossing.Stokes.ImageQuotient

noncomputable section
namespace SteinbergForms.Lifting
open GaussianFoundations CategoryTheory Limits Degrees Filter Topology RankTwoForms Finset Nets
open RamanujanBound hiding len len_nonneg len_add
open ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {B J ι κ : Type} [Ring B] [Algebra ℚ B] {𝒜 : Degrees B J} {σ : J → Type} [∀ a, Finite (σ a)] [Fintype κ] [DecidableEq κ]
  {n W : ℕ} {A : Nets κ n} {S : ι → A.Parts} {ν : Sides ι κ} {F : Functional S ν W} {θ : ℝ}

structure Rep.Chain (R : Rep (Data.lin K) 𝒜 σ) (θ : ℝ) where
  step : ℕ → ∀ a, K.Mod (σ a)
  stable (k) : R.Stable (step k)
  anti : Antitone step
  twist_le (k a) : twist θ (step k a) ≤ step (k + 1) a

namespace Rep.Chain
variable {R : Rep (Data.lin K) 𝒜 σ} (Q : R.Chain θ)

theorem step_within (k l a) : Q.step k a ≲ Q.step l a := by
  induction l with
  | zero => exact (Q.anti k.zero_le a).within
  | succ l ih => exact ih.trans ⟨θ, Q.twist_le l a⟩

abbrev pair (k l : ℕ) (h : k ≤ l) : R.Pair := ⟨_, _, Q.stable k, Q.stable l, Q.anti h, Q.step_within k l⟩
abbrev layer (k : ℕ) := Q.pair k (k + 1) k.le_succ
abbrev total (s : ℕ) := Q.pair 0 s s.zero_le

theorem abs_sub_le {σ : (κ → ℕ) → Type} [∀ a, Finite (σ a)] {R : Rep (Data.lin K) A.degrees σ} (Q : R.Chain θ) (long : F.IsLong) {s} (t : Tors S (Q.total s).mod) :
    |F (Q.total s).mod.ranks - ∑ k ∈ range s, F (Q.layer k).mod.ranks| ≤ W * ∑ k ∈ range s, A.defect W (Q.layer k).mod := by
  have e : Q.pair (s - s) s (Nat.sub_le ..) = Q.total s := by simp
  have a := long.sub (k := s) (N := fun j => (Q.pair (s - j) s (Nat.sub_le ..)).mod) (P := fun j => (Q.layer (s - 1 - j)).mod) (e ▸ t) fun j l => by
    have le : Q.step (s - j) ≤ Q.step (s - (j + 1)) := Q.anti (by omega)
    apply Pair.ext_of <;> simp [show s - 1 - j = s - (j + 1) by omega, show s - (j + 1) + 1 = s - j by omega, le, Q.anti (Nat.sub_le s j)]
  have z (W) : A.size W (Q.pair (s - 0) s (Nat.sub_le ..)).mod = 0 := by simp [size]
  have b := F.valid.abs_le (N := (Q.pair (s - 0) s (Nat.sub_le ..)).mod) fun _ => ⟨0, fun a => by
    rw [pow_zero, Pair.act_eq_zero _ (A.degrees.one_mem a)]; exact (Q.stable s).image_le (A.degrees.one_mem a)⟩
  rw [z, mul_zero, abs_nonpos_iff] at b
  rw [sum_range_reflect fun k => F (Q.layer k).mod.ranks, sum_range_reflect fun k => A.defect W (Q.layer k).mod, b, sub_zero] at a
  grw [A.defect_le_size W (Q.pair (s - 0) s _).mod, z, mul_zero, zero_add] at a
  rwa [e] at a

theorem twist_total (s : ℕ) (a) : twist (s * θ) (Q.step 0 a) ≤ Q.step s a := by
  induction s with
  | zero => simp
  | succ s ih => grw [← Q.twist_le, ← ih, twist_twist, Nat.cast_succ, add_one_mul, add_comm]

end Rep.Chain

theorem Nets.window_le {U a} (l : U ≤ W) (m : a ∈ window κ U) : a ∈ window κ W := mem_window.2 fun k => (mem_window.1 m k).trans l

theorem zassenhaus {L : Type*} [Lattice L] [IsModularLattice L] {a b x y z : L} (p : b ≤ a) (q : y ≤ x) (r : z ≤ y) :
    (a ⊓ x ⊔ (a ⊓ y ⊔ (b ⊔ z)) = a ⊓ x ⊔ (b ⊔ z) ∧ a ⊓ x ⊓ (a ⊓ y ⊔ (b ⊔ z)) = b ⊓ x ⊔ a ⊓ y) ∧
      a ⊓ x ⊔ (b ⊓ x ⊔ y) = a ⊓ x ⊔ y ∧ a ⊓ x ⊓ (b ⊓ x ⊔ y) = b ⊓ x ⊔ a ⊓ y := by
  have u := inf_sup_assoc_of_le b q
  have v := inf_sup_assoc_of_le y (inf_le_of_right_le (a := x) p)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> order

theorem apart_eq [Finite ι] {X Y Z : K.Mod ι} (w : X ⊔ Y ≲ Z) : apart (X ⊔ Z) (Y ⊔ Z) = 2 * len (X ⊔ Y) Z - len X Z - len Y Z := by
  have := len_sup_eq Y X Z (by rwa [sup_comm])
  rw [sup_comm] at this
  simp only [apart, Subquot.gap_eq_len, len_sup_of_le (le_sup_right : Z ≤ _)]; linarith [len_sup_eq X Y Z w]

theorem Rep.IsSmall.tors_of_le {σ : (κ → ℕ) → Type} [∀ a, Finite (σ a)] {R : Rep K A.degrees σ} (r : R.IsSmall S) {T : (R.map sub).Pair} (h : ∀ a, twist θ (T.top a) ≤ T.bot a)
    (M : (R.map sub).Pair) (t : M.top ≤ T.top) (b : T.bot ≤ M.bot) : Tors S M.mod := r.tors fun a => (twist_le_twist le_rfl (t a)).trans ((h a).trans (b a))

namespace Shape
variable {α : Type} [Fintype α] [DecidableEq α] (𝔣 : Shape 𝒜 A α) {R : Rep K 𝒜 σ}

abbrev pair (P : (R.map sub).Pair) : (𝔣.rep (R.map sub)).Pair := ⟨_, _, 𝔣.stable P.upper none, 𝔣.stable P.lower none, fun _ => P.le _, fun _ => P.fin _⟩

variable {𝔣} in
def Row.Strict (f g : 𝔣.Row) (Q : (R.map sub).Chain θ) (s : ℕ) (a : κ → ℕ) (e : ℝ) : Prop :=
  len (g.image (R.map sub) (Q.step 0) a) (Q.step s _) ≤ ∑ k ∈ range s, len (f.image (R.map sub) (Q.step k) a) (Q.step (k + 1) _) + e ∧
    ∑ k ∈ range s, len (f.image (R.map sub) (Q.step k) a) (g.image (R.map sub) (Q.step 0) a ⊔ Q.step (k + 1) _) ≤ e

variable {𝔣} in
omit [Fintype κ] [DecidableEq α] in
theorem Row.Strict.sum_le {f g : 𝔣.Row} {Q : (R.map sub).Chain θ} {s a e} (h : f.Strict g Q s a e) :
    ∑ k ∈ range s, apart (g.image (R.map sub) (Q.step 0) a ⊓ Q.step k _ ⊔ Q.step (k + 1) _) (f.image (R.map sub) (Q.step k) a ⊔ Q.step (k + 1) _) ≤ 3 * e := by
  obtain ⟨x, y⟩ := h
  have l := g.image_le (Q.stable 0) a
  generalize g.image (R.map sub) (Q.step 0) a = G at x y l
  have t : len G (Q.step s _) = ∑ k ∈ range s, len (G ⊓ Q.step k _) (Q.step (k + 1) _) := by
    clear x y
    induction s with
    | zero => simpa using len_of_le l
    | succ s ih => rw [sum_range_succ, ← ih, len_eq_of_le_right G (Q.anti s.le_succ _) (l.trans_within (Q.step_within ..))]
  rw [sum_congr rfl (g := fun k => 2 * len (f.image (R.map sub) (Q.step k) a) (G ⊔ Q.step (k + 1) _) + len (G ⊓ Q.step k _) (Q.step (k + 1) _) -
    len (f.image (R.map sub) (Q.step k) a) (Q.step (k + 1) _)) fun k _ => ?_, sum_sub_distrib, sum_add_distrib, ← mul_sum]
  · linarith
  have m := f.image_le (Q.stable k) a
  have w := (sup_le m (inf_le_right (a := G))).trans_within (Q.step_within k (k + 1) _)
  rw [apart_eq (by rwa [sup_comm]), sup_comm, len_sup_eq _ _ _ w, inf_comm G, inf_sup_assoc_of_le _ (Q.anti k.le_succ _), inf_comm _ (G ⊔ _), len_inf_of_le m]; ring

variable (ι κ n W) in
theorem exists_chain : ∃ C : ℕ, ∀ {K : Lin} [Tensor K] [ValuedField K] {B J α : Type} [Ring B] [Algebra ℚ B] [Fintype α] [DecidableEq α] {𝒜 : Degrees B J} {σ : J → Type}
    [∀ a, Finite (σ a)] {A : Nets κ n} {S : ι → A.Parts} {ν} {F : Functional S ν W} {𝔣 : Shape 𝒜 A α} (f g : Bool → 𝔣.Row) {R : Rep K 𝒜 σ} {θ e}
    (Q : (R.map sub).Chain θ) (s), F.IsLong → (𝔣.rep R).IsSmall S → 0 ≤ θ → (f false).image (R.map sub) ≤ (f true).image (R.map sub) →
    (g false).image (R.map sub) ≤ (g true).image (R.map sub) → (∀ b, ∀ a ∈ window κ C, (f b).Strict (g b) Q s a e) →
    |F ((g true).pair (g false) (Q.total s)).mod.ranks - ∑ k ∈ range s, F ((f true).pair (f false) (Q.layer k)).mod.ranks| ≤
      (W + 1) * C * (∑ k ∈ range s, A.defect C ((f true).pair (f false) (Q.layer k)).mod + 6 * #(window κ C) * e) := by
  refine (Rep.Pair.exists_near ι κ n W W).imp fun C near K _ _ B J α _ _ _ _ 𝒜 σ _ A S ν F 𝔣 f g R θ e Q s long r p lf lg strict => ?_
  let T := (g true).pair (g false) (Q.total s)
  let G (b) := (g b).image (R.map sub) (Q.step 0)
  have st (b k) := ((g b).stable (Q.stable 0)).inf (𝔣.stable (Q.stable k) none)
  let U : (𝔣.rep (R.map sub)).Chain θ := ⟨_, fun k => (st true k).sup T.lower, fun _ _ l _ => sup_le_sup_right (inf_le_inf_left _ (Q.anti l _)) _,
    fun k a => (GaussianFoundations.Hom.map_sup ..).trans_le (sup_le_sup ((GaussianFoundations.Hom.map_inf ..).trans_le (inf_le_inf (twist_le _ p) (Q.twist_le ..))) (twist_le _ p))⟩
  have eq : U.total s = T := Rep.Pair.ext (funext fun a => congrArg (· ⊔ _) (inf_eq_left.2 ((g true).image_le (Q.stable 0) a)))
    (sup_eq_right.2 (inf_le_right.trans le_sup_right))
  have a := U.abs_sub_le long (r.tors (P := U.total s) (U.twist_total s))
  let M (k) : (𝔣.rep (R.map sub)).Pair := ⟨_, _, (st true k).sup (𝔣.stable (Q.stable (k + 1)) none), (st false k).sup (𝔣.stable (Q.stable (k + 1)) none),
    fun a => sup_le_sup_right (inf_le_inf_right _ (lg _ a)) _, fun a => (sup_le inf_le_right (Q.anti k.le_succ _)).trans_within ((Q.step_within ..).trans le_sup_right.within)⟩
  have same (k) (l : k ∈ range s) : (U.layer k).mod.ranks = (M k).mod.ranks := by
    let P : (𝔣.rep (R.map sub)).Pair := ⟨_, _, st true k, (st false k).sup (st true (k + 1)), fun a => sup_le (inf_le_inf_right _ (lg _ a))
      (inf_le_inf_left _ (Q.anti k.le_succ _)), fun a => ⟨θ, le_sup_of_le_right ((GaussianFoundations.Hom.map_inf ..).trans_le (inf_le_inf (twist_le _ p) (Q.twist_le ..)))⟩⟩
    have iso (N : (𝔣.rep (R.map sub)).Pair) (h : ∀ a, P.top a ⊔ N.bot a = N.top a ∧ P.top a ⊓ N.bot a = P.bot a) : P.mod.ranks = N.mod.ranks :=
      have s := Rep.Pair.sends_one (P := P) (Q := N) (fun a => le_sup_left.trans (h a).1.le) fun a => (h a).2.ge.trans inf_le_right
      have := s.isIso (fun a => by simpa only [Lin.Map.preimage_one] using (h a).2.le) fun a => by simpa only [Lin.Map.image_one] using (h a).1.ge
      Mod.ranks_congr (asIso s.hom)
    have law (a) := zassenhaus (lg (Q.step 0) a) (Q.anti k.le_succ (𝔣.deg none a)) (Q.anti (show k + 1 ≤ s from mem_range.1 l) (𝔣.deg none a))
    exact (iso (U.layer k) fun a => (law a).1).symm.trans (iso (M k) fun a => (law a).2)
  have b := sum_le_sum (s := range s) fun k _ => near F (𝔣.pair (Q.layer k)) (M k) ((f true).pair (f false) (Q.layer k)) (r.tors_of_le fun _ => Q.twist_le ..)
    (fun a => sup_le (sup_le inf_le_right (Q.anti k.le_succ _)) (Row.top_le ..)) (le_inf le_sup_right le_sup_right)
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_comm] at b
  grw [sum_le_card_nsmul (window κ C) _ (6 * e) fun a m => by
    simp only [M, Pi.sup_apply, Pi.inf_apply, ← sup_assoc, fun X => sup_eq_left.2 (lf X a), sum_add_distrib]
    linarith [(strict true a m).sum_le, (strict false a m).sum_le]] at b
  rw [eq, sum_congr rfl fun k l => congrArg F (same k l), sum_congr rfl fun k l => defect_of_ranks ((same k l).trans (one_smul ℝ _).symm) W] at a
  have x := abs_sum_le_sum_abs (fun k => F (M k).mod.ranks - F ((f true).pair (f false) (Q.layer k)).mod.ranks) (range s)
  have y := sum_nonneg (s := range s) fun k _ => A.defect_nonneg W (M k).mod
  simp only [one_mul, sum_sub_distrib, nsmul_eq_mul] at a x b
  grw [abs_sub_le _ (∑ k ∈ range s, F (M k).mod.ranks), a, x]
  linear_combination (W + 1 : ℝ) * b + y + (W : ℝ) * (abs_nonneg _).trans x

end Shape

structure Piece.Quotient {σ : (κ → ℕ) → Type} [∀ a, Finite (σ a)] (N : Piece K S) (R : Rep K A.degrees σ) (X : Bool → ∀ a, K.Sub (σ a)) where
  adic : R.IsAdic S
  stable (b) : R.Stable (X b)
  le : X false ≤ X true
  π (a) : K.Map (σ a) (N.σ a)
  comm : R.Commutes N.R π ⊤
  ker_eq (a) : (π a).ker = X false a
  act_eq (a) : (π a).act (lat (X true a)) = lat (N.V a)

section
variable {σ : (κ → ℕ) → Type} [∀ a, Finite (σ a)] {R R' : Rep K A.degrees σ} (e : ∀ {a b s}, s ∈ A.hom a b → R.act a b s = R'.act a b s)
include e

omit [Tensor K] [ValuedField K] [Fintype κ] in
theorem Rep.Stable.congr {X} (h : R.Stable X) : R'.Stable X := ⟨fun m => e m ▸ h.mem m, fun l => e (A.degrees.one_mem _) ▸ h.one l⟩

omit [Fintype κ] in
theorem Rep.IsAdic.congr (h : R.IsAdic S) : R'.IsAdic S :=
  ⟨⟨fun i => (h.small i).imp fun _ => And.imp_right fun k a => by rw [← e (A.degrees.one_mem a), ← e (Forms.mem_hom (S i).ϖ_mem)]; exact k a⟩, fun m => e m ▸ h.integral m⟩

def Piece.Quotient.congr {N : Piece K S} {X} (g : N.Quotient R X) : N.Quotient R' X :=
  { g with adic := g.adic.congr e, stable b := (g.stable b).congr e, comm _ _ _ _ m := e m ▸ g.comm m }

end

theorem Piece.exists_quotient {σ : (κ → ℕ) → Type} [∀ a, Finite (σ a)] {R : Rep K A.degrees σ} {X : Bool → ∀ a, K.Sub (σ a)} (r : R.IsAdic S) (h : ∀ b, R.Stable (X b))
    (le : X false ≤ X true) : ∃ N : Piece K S, Nonempty (N.Quotient R X) := by
  obtain ⟨_, π, adic, comm, -, k⟩ := exists_quot ⟨r, h false⟩
  refine ⟨⟨adic, (h true).image (comm.mono le_top)⟩, r, h, le, π, comm, fun a => (k a).1, fun a => le_antisymm
    (le_lat_iff.2 ⟨by simp, (act_mono _ (lat_le_ball _)).trans (k a).2.1⟩) (le_of_eq_of_le ((act_congr (b := 1) ?_).trans (act_one _)).symm (act_mono _ (lat_mono ?_)))⟩
  · rw [span_lat, Lin.Map.image_le_iff]; exact fun x _ => by simpa using (k a).1.ge ((k a).2.2 x)
  · exact Lin.Map.image_le_iff.2 fun x m => by simpa using add_mem (le a ((k a).2.2 x)) m

variable (ι κ n W) in
theorem Piece.exists_deep (U : ℕ) : ∃ C : ℕ, ∀ {K : Lin} [Tensor K] [ValuedField K] {σ : _ → Type} [∀ a, Finite (σ a)] {A : Nets κ n} {S : ι → A.Parts} {ν}
    {F : Functional S ν W} {R : Rep K A.degrees σ} {X} {N : Piece K S}, N.Quotient R X → F.IsLong → ∀ x, N.defect (C + W) < x → ∀ᶠ θ in atTop, ∀ T P : (R.map sub).Pair,
    (∀ a, lat (X true a) ≤ T.top a ∧ T.top a ≤ ball 0 ∧ twist θ (T.top a) = T.bot a) → P.top ≤ T.top → T.bot ≤ P.bot →
    (∀ a ∈ window κ C, apart (P.top a) (lat (X true a) ⊔ T.bot a) ≤ θ * x ∧ apart (P.bot a) (lat (X false a) ⊔ T.bot a) ≤ θ * x) →
    |F P.mod.ranks - θ * N.number F| + A.defect U P.mod ≤ (C * (1 + 2 * #(window κ C)) + W) * (θ * x) := by
  refine (Rep.Pair.exists_near ι κ n W U).imp fun C near K _ _ σ _ A S ν F R X N g long x lt => ?_
  filter_upwards [eventually_gt_atTop 0, (N.lattice.tends.defect (C + W)).eventually_le_const lt] with θ p d T P h top bot close
  have st (b) := (g.adic.lattice (g.stable b)).stable.sup T.lower
  let Q : (R.map sub).Pair := ⟨_, _, st true, st false, fun a => sup_le_sup_right (lat_mono (g.le a)) _,
    fun a => (sup_le (h a).1 (T.le a)).trans_within (Within.trans (T.fin a) le_sup_right.within)⟩
  have l := g.adic.lattice (g.stable true)
  let M : (R.map sub).Pair := ⟨_, _, l.stable, (g.adic.lattice (g.stable false)).stable.sup (l.stable.twist θ), fun a => sup_le (lat_mono (g.le a)) (twist_le _ p.le),
    fun a => ⟨θ, le_sup_right⟩⟩
  have z (a) : (g.π a).act (lat (X false a)) = ⊥ := span_eq_bot.1 (by simpa using bot_unique (Lin.Map.image_le_iff.2 (g.ker_eq a).ge))
  have s := Rep.Pair.sends_one (P := M) (Q := Q) le_sup_left fun a => sup_le_sup_left ((twist_le_twist le_rfl (h a).1).trans (h a).2.2.le) _
  have := s.isIso (fun a => by
    simp only [M, Q, Pi.sup_apply, Lin.Map.preimage_one, sup_comm (lat _)]
    grw [← inf_sup_assoc_of_le _ (lat_mono (g.le a)), ← (h a).2.2, twist_le_twist le_rfl (h a).2.1, lat_le_sub (X true a), twist_lat, twist_ball, add_zero])
    fun a => by simpa only [Lin.Map.image_one] using! sup_le_sup_left le_sup_right _
  have t := ((g.comm.map sub).mono (Y := M.top) fun _ => by simp).sends (Q := N.lattice.cut θ) (fun a => (g.act_eq a).le) fun a =>
    (act_sup ..).trans_le (by rw [z, act_twist, g.act_eq, bot_sup_eq]; simp only [abs_of_pos p, le_rfl])
  have := t.isIso (fun a => by
    change lat _ ⊓ (g.π a).submodulePreimage (twist |θ| _) ≤ lat _ ⊔ _
    dsimp only; rw [abs_of_pos p, ← g.act_eq, ← act_twist, preact_act, sup_comm (twist _ _), ← inf_sup_assoc_of_le _ (twist_le _ p.le), lat_inf_sub, g.ker_eq, inf_eq_right.2 (g.le a)])
    fun a => (g.act_eq a).ge.trans le_sup_left
  have e := Mod.ranks_congr ((asIso s.hom).symm ≪≫ asIso t.hom)
  have b := near F T P Q (g.adic.tors_of_le fun a => (h a).2.2.le) (sup_le top fun a => sup_le (h a).1 (T.le a)) (le_inf bot le_sup_right)
  replace d {U} (l : U ≤ C + W) := (defect_le_defect _ l).trans ((div_le_iff₀' p).1 d)
  have c := N.abs_number_sub_le long p
  rw [abs_sub_comm, div_sub' p.ne', abs_div, abs_of_pos p, ← mul_div_assoc, div_le_div_iff_of_pos_right p] at c
  grw [d le_add_self] at c
  grw [defect_of_ranks (e.trans (one_smul ℝ _).symm), e, d le_self_add, sum_le_card_nsmul (window κ C) (fun a => apart (P.top a) (Q.top a) + apart (P.bot a) (Q.bot a)) _
    fun a m => add_le_add (close a m).1 (close a m).2, nsmul_eq_mul] at b
  linarith [abs_sub_le (F P.mod.ranks) (F (N.lattice.cut θ).mod.ranks) (θ * N.number F)]

end SteinbergForms.Lifting

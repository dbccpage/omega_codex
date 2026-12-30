import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.Kunneth
import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.MiddleFibre
import Gln.GaussianModel.SteinbergForms.Crossing.Sections.Kunneth

noncomputable section
namespace SteinbergForms.Crossing.Spread
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Descent Filling Sections Lifting.Field MeasureTheory
open Filling.Divisor (std)
open Sections.Mapping (Room)

variable [Datum] {O : SteinbergRankThree.Origin} [Sheaves O.L] [Places O.L] {C : TrueCover O} [C.Large] {E E' Fn K : Lin} [Tensor E] [Complete E] [IsRich E] [Tensor E'] [Complete E']
  [Tensor Fn] [Complete Fn] [IsRich Fn] [Tensor K] [ValuedField K] {𝔰 : Scope C E} {𝓜₀ : SteinbergForms.Model 𝔰} [𝓜₀.S.Smooth] {e : 𝔾c → ℝ} {B : Basis 𝓜₀ e} {Φ : Type} [Group Φ]
  [TopologicalSpace Φ] {𝓕 : Functions 𝔾c Φ E' Fn} {𝓜 : 𝓕.Framed} [SteinbergRankThree.Datum] [HasRationals K] {W : Spread B 𝓜} {S T U R : Set Site} {Y : Fibre n K} {map : Y.Pt → SitedFieldEmbedding Fn K}
set_option linter.unusedSectionVars false

instance (μ : Sections.Mapping 𝔾c Y) : MulAction 𝔾c μ.P := μ.action

variable (W S Y map) in
structure Scene where
  {μ : Sections.Mapping 𝔾c Y}
  o : μ.Over 𝓜₀.v.toGround
  {N : Lin}
  [tensor : Tensor N]
  [complete : Complete N]
  [rich : IsRich N]
  {i : SitedFieldEmbedding B.K N}
  {f : SitedFieldEmbedding N K}
  Γ : Copies B i f
  P : ValuedPow (hyperfilter ℕ) 1 K
  emb : o.emb = ground B (f.comp i)
  holds : W.Holds S
  off : Disjoint S Y.sites
  int : Integrable e
  symm (g) : e g⁻¹ = e g
  late {y v t} : W.Bundle y v t S →
    Late μ.var.toGround (Cyc.size 𝔾c Unit v) B.𝒰 (o.frame y.frame) y.cell (f.comp i <| W.u <| t ·) ∧
      ∀ g m p, Finset.univ.sup (μ.covering.parts (o.frame y.frame) (y.cell.about g) (f.comp i (W.u (t m))) · p) = map p (𝓕.translate g (W.fn y (t m)))

namespace Scene
attribute [instance] tensor complete rich
variable (X : Scene W S Y map) {q : ℕ} [NeZero q] {Z : Y.Pt → Bool} {d : Width} {v : ℝ}

theorem three : 2 < n := Nat.succ_le_succ Base.two_le_m

def length : ℕ := max n (2 * 𝔾c.m) + 1

theorem long : max n (2 * 𝔾c.m) < length := Nat.lt_succ_self _

abbrev whole : SitedFieldEmbedding B.K K := X.f.comp X.i

def term (k : Fin B.r) : ℕ → E'.Sub Unit := (X.holds.bundle k).choose

theorem _root_.SteinbergForms.Crossing.Spread.Bundle.larger {y t w} (b : W.Bundle y v t S) (l : v ≤ w) : W.Bundle y w t S := { b with whole := b.whole.mono l, part := b.part.mono l }

theorem term_spec : ∀ᶠ v in atTop, ∀ k, W.Bundle (B.y k) v (X.term k) S :=
  eventually_all.2 fun k => let ⟨v, b⟩ := (X.holds.bundle k).choose_spec; (eventually_ge_atTop v).mono fun _ => b.larger

theorem continuous (cut : Y.HasCut Z q) {y t} (b : W.Bundle y v t S)
    (big : n ^ 3 • X.μ.orders (Cyc.size 𝔾c Unit v) ≤ d) {x : 𝔾c → ℝ}
    (has : ∀ g, HasNumber B.𝒰 (fun _ => Y) (fun _ => Z) q (fun i p => map p (𝓕.translate g (W.fn y (t i)))) (std n d) (x g)) :
    Continuous x ∧ ∀ g, |x g| ≤ (std n d).most q + 1 := by
  have : Unbounded (Filter.comap (@Prod.fst ℕ 𝔾c) (B.𝒰 : Filter ℕ)) := ⟨_, tendsto_comap.mono_right B.le_atTop⟩
  have p := ((X.late b).1.split_about (l := .comap Prod.fst (B.𝒰 : Filter ℕ)) (fun _ : ℕ × 𝔾c => X.μ.covering) three X.μ.pos (fun _ => X.μ.stretch) tendsto_comap
    (fun _ => ⟨X.off.mono_left ((X.o.sites_eq y.mem).trans_subset b.sites), On.compl (X.whole.on (W.u.on (b.on _))) X.off.symm⟩) Prod.snd).presented
      (D := std n d) (fun _ => cut) (by rwa [Divisor.deg_std])
  unfold total at p; simp only [(X.late b).2] at p
  have far (g) := (p.comp (f := (·, g)) (l' := B.𝒰) (tendsto_comap_iff.2 tendsto_id)).tendsto_far (has g)
  refine ⟨continuous_iff_continuousAt.2 fun g => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_,
    fun g => le_of_tendsto (far g).abs (p.comp (f := (·, g)) (l' := B.𝒰) (tendsto_comap_iff.2 tendsto_id)).bounded⟩
  obtain ⟨δ, pos, h⟩ := Presented.uniform (l := B.𝒰) (Y := fun _ => Y) (Z := fun _ => Z) (A := fun i g p => map p (𝓕.translate g (W.fn y (t i)))) p pos
  exact (b.terms.eventually_dist_le g pos).mono fun u l => le_of_tendsto ((far u).sub (far g)).abs <|
    h.mono fun i h => h u g fun _ => ((map _).dist_eq ..).trans_le (by simpa only [fn_terms] using l i)

def coord (A : Acting T q Y Z) (ℓ : Line 𝓜₀.v.toGround R) (room : Room T U R Y) {D} (wide : X.μ.Wide D) (β : ℕ → Cell 𝔾c) : Fin B.r → ℝ :=
  Classical.epsilon fun z => ∀ slim, (X.o.path (β := β) A ℓ room three wide long slim).HasCoords B X.whole S z

set_option maxHeartbeats 800000 in
theorem exists_pair {T U R : Bool → Set Site} {q : Bool → ℕ} [∀ c, NeZero (q c)] {Z : Bool → _} {A : ∀ c, Acting (T c) (q c) Y (Z c)} (has : ∀ c, X.o.HasModels X.f X.P (A c))
    (ℓ : ∀ c, Line 𝓜₀.v.toGround (R c)) (room : ∀ c, Room (T c) (U c) (R c) Y) {w : Bool → Fin 2 → ℚ} (wide : ∀ c, X.μ.Wide (std n (w c ·))) (off : ∀ c, Disjoint (U c ∪ R c) S)
    {π : Bool → Equiv.Perm Site} (few : ∀ c, {s | π c s ≠ s}.Countable) (fix : ∀ c, ∀ s ∈ S ∪ R c, π c s = s)
    (far : Disjoint (π true '' U true ∪ R true) (π false '' U false ∪ R false)) :
      ∃ b : Frames.Box fun c => ((A c).frames (wide c).ample).moved (π c), ∀ (β : Bool → _) (slim : ∀ _, _),
        letI p (c) := X.o.path (β := β c) (A c) (ℓ c) (room c) three (wide c) long (slim c)
        letI z (c) := X.coord (A c) (ℓ c) (room c) (wide c) (β c)
        letI p' (c) := (p c).moved fun s m => fix c s (.inr ((ℓ c).sites_path (β c) (length + 1) m))
        (∀ c, (p c).HasCoords B X.whole S (z c)) ∧ b.Two B.𝒰 e (threshold₂ 𝓜₀.S 2 length length) (p' true) (p' false) (∑ a, ∑ b, z true a * B.matrix⁻¹ a b * z false b) := by
  have away (c) : Disjoint (π c '' U c) S := Set.disjoint_left.2 fun s ⟨t, u, e⟩ m => (off c).ne_of_mem (.inl u) m ((π c).injective (e.trans (fix c s (.inl m)).symm))
  obtain ⟨α, slim⟩ := (eventually_thin_cell_and_star 𝓜₀.S).exists
  obtain ⟨b⟩ := Frames.box_of_plain (X := fun c => ((A c).frames (wide c).ample).moved (π c))
    (fun c => (has c (β := fun _ => α) (ℓ c) (room c) three (wide c) long fun _ => slim).plain.moved _) 
    (far.mono (le_sup_of_le_left (Set.image_mono (room _).sub)) (le_sup_of_le_left (Set.image_mono (room _).sub)))
  refine ⟨b, fun β slim => ?_⟩
  let p (c) := X.o.path (β := β c) (A c) (ℓ c) (room c) three (wide c) long (slim c)
  have sub (c) : (p c).sites ⊆ R c := (ℓ c).sites_path (β c) (length + 1)
  have still (c s) (m : s ∈ (p c).sites) := fix c s (.inr (sub c m))
  obtain ⟨_, basis⟩ := X.term_spec.exists
  obtain ⟨r, int⟩ := HasRationals.out (K := K)
  obtain ⟨z, one, two⟩ := X.Γ.paths (p := fun c => (p c).moved (still c)) (v := 2) (r.codRestrict (Absolute.integers ⊤) fun x => ⟨SteinbergRankThree.Bop.norm_le_one_iff.1 (int x), trivial⟩)
    X.int X.symm X.emb (fun c => (has c ..).moved (still c)) (fun _ => rfl) X.holds.countable
    (fun c => (away c).union_left ((off c).mono_left ((sub c).trans le_sup_right))) (far.mono (Set.union_subset_union_right _ (sub _)) (Set.union_subset_union_right _ (sub _)))
    fun k => ⟨(B.isBundle k).fits, (basis k).sites, (basis k).rel ▸ on_ultralimit (.of_forall fun i => W.u.on ((basis k).on i))⟩
  have h (c) : (p c).HasCoords B X.whole S (z c) := fun y v t b lim sites on =>
    (p c).one_moved (still c) (few c) (fun i => ⟨b.fits, sites, X.whole.on (on i)⟩) (fun s m => fix c s (.inl m)) X.holds.countable (one c b lim sites on)
  have eq (c) : X.coord (A c) (ℓ c) (room c) (wide c) (β c) = z c := funext fun k => by
    have use {z} (h : (p c).HasCoords B X.whole S z) := h (B.isBundle k) (basis k).rel (basis k).sites fun i => W.u.on ((basis k).on i)
    simpa only [coords_basis, single_one_dotProduct] using (use (z := X.coord (A c) (ℓ c) (room c) (wide c) (β c)) (Classical.epsilon_spec (p := fun z =>
      ∀ slim, (X.o.path (β := β c) (A c) (ℓ c) (room c) three (wide c) long slim).HasCoords B X.whole S z) ⟨_, fun _ => h c⟩ (slim c))).unique (use (h c))
  simp only [eq]
  exact ⟨h, by simpa only [p, Line.length_path] using two b⟩

variable {A : Acting T q Y Z} (has : X.o.HasModels X.f X.P A) (ℓ : Line 𝓜₀.v.toGround R) (room : Room T U R Y) (off : Disjoint (U ∪ R) S)

include has off in
theorem hasCoords {w : Fin 2 → ℚ} (wide : X.μ.Wide (std n (w ·))) {β} (slim) :
    (X.o.path (β := β) A ℓ room three wide long slim).HasCoords B X.whole S (X.coord A ℓ room wide β) := by
  obtain ⟨R', c, d, h⟩ := exists_line (F := 𝓜₀.v.toGround) ((room.countable.union room.countable').union X.holds.countable)
  simp only [Set.disjoint_union_left] at d
  obtain ⟨π, few, fix, away⟩ := exists_away room.countable ((X.holds.countable.union c).union room.countable')
    (((off.mono_left le_sup_left).union_right d.1.1).union_right room.off)
  obtain ⟨_, h⟩ := X.exists_pair (U := fun _ => U) (π := (cond · 1 π)) (R := (cond · R R')) (A := fun _ => A) (fun _ => has) (Bool.rec (h _ ℓ.bounds).choose ℓ)
    (Bool.rec { room with countable' := c, off := d.1.1 } room) (fun _ => wide) (Bool.rec ((off.mono_left le_sup_left).union_left d.2.symm) off)
    (Bool.rec few (by simp)) (Bool.rec (fun s m => fix s (.inl m)) (by simp)) (((away.union_right d.1.1).mono_left (Set.image_id U).le).union_left (.union_right (Set.disjoint_right.2 fun s ⟨t, u, e⟩ m =>
      room.off.ne_of_mem u m (π.injective (e.trans (fix s (.inr m)).symm))) d.1.2))
  exact (h (fun _ => β) fun _ => slim).1 true

variable (A) in
def vector (d : Width) : (Fin B.r → ℝ) × ℝ := Y.unit⁻¹ •
  (fun k => ∫ g, e g * Classical.epsilon (X.o.Numbers B.𝒰 A (B.y k) (X.whole <| W.u <| X.term k ·) (std n d)) g, (A.gauge.frames (std n d)).number A.cut.number * ∫ g, e g)

variable (v d) in
abbrev Starts (ω : Width) := X.μ.Starts length (std n d) (Cyc.size 𝔾c Unit v) (max 1 (max (threshold 𝓜₀.S 2 length v) (Cyc.size 𝔾c Unit v))) ω

include has off in
theorem counts (s : X.Starts d v ℓ.ω) (basis : ∀ k, W.Bundle (B.y k) v (X.term k) S) : W.Counts S Y map Z q v d (X.vector A d) ∧
    ∀ k, Tendsto (fun β => X.coord A ℓ room (s.wide true) β k / ℓ.scale β length) (nested 𝔾c.thin) (𝓝 (Y.unit * (X.vector A d).1 k)) := by
  let I := {p : _ × (ℕ → _) // W.Bundle p.1 v p.2 S}
  let b (k) : I := ⟨(B.y k, X.term k), basis k⟩
  have late (p : I) := X.late p.2
  have valid (p : I) (m) : (p.1.1.at' (X.whole (W.u (p.1.2 m)))).Valid S := ⟨p.2.whole.fits, p.2.sites, X.whole.on (W.u.on (p.2.on m))⟩
  obtain ⟨ξ, lim, sum⟩ := X.o.exists_vector A ℓ room three long s (y := fun p : I => p.1.1) (late · |>.1) valid X.holds.countable off X.int (big := fun _ => threshold 𝓜₀.S 2 length v)
    (fun p => by
      gcongr; exact (pi_norm_le_iff_of_nonempty _).2 fun k => (abs_of_pos (p.1.1.frame.width_pos k)).trans_le (X.o.width p.1.1.mem ▸ ((late p).1.within.width () k).2))
    (c := (coords B ·.1.1)) (b := b) (coords_basis B) (z := fun k => X.coord A ℓ room (s.wide k)) fun k p => .of_forall fun β slim => by
      simpa only [Line.length_path] using X.hasCoords has ℓ room off (s.wide k) slim p.2.whole p.2.rel p.2.sites fun m => W.u.on (p.2.on m)
  have ex (p : I) := X.o.exists_numbers A room three (late p).1 (valid p) off s.big
  have eq : (X.vector A d).1 = Y.unit⁻¹ • ξ := congrArg (Y.unit⁻¹ • ·) (funext fun k => by simpa [b, coords_basis] using sum _ _ (Classical.epsilon_spec (ex (b k))))
  have pos := Y.unit_pos
  refine ⟨fun y t b => ?_, by simpa [eq, pos.ne'] using lim⟩
  let p : I := ⟨(y, t), b⟩
  obtain ⟨f, h⟩ := ex p
  specialize sum p f h
  choose x has h using h
  unfold total at has; simp only [(late p).2] at has
  obtain ⟨c, bound⟩ := X.continuous A.hasCut b (s.big.trans_eq (Divisor.deg_std _)) has
  refine ⟨x, has, ?_⟩
  have := integral_sub ((X.int.mul_bdd c.aestronglyMeasurable (.of_forall bound)).const_mul Y.unit)
    (X.int.const_mul ((1 - rk y.frame.space) * (A.gauge.frames (std n d)).number A.cut.number))
  rw [integral_congr_ae (g := fun g => y.frame.unit * (e g * f g)) (.of_forall fun g => by linear_combination -e g * h g)] at this
  simp only [integral_const_mul, sum, p] at this
  rw [value, eq]; simp only [vector, dotProduct_smul, Prod.smul_snd, smul_eq_mul]; field_simp; linarith

include X in
theorem exists_room {V : Set Site} (c : Tᶜ.Countable) (v : V.Countable) (sub : V ⊆ T) (off : Disjoint V Y.sites) :
    ∃ U R, Room T U R Y ∧ Disjoint (U ∪ R) V ∧ ∀ ω : Width, (∀ a, ω a ∈ Set.Icc 1 2) → ∃ ℓ : Line 𝓜₀.v.toGround R, ℓ.ω = ω := by
  obtain ⟨U, le, u, inf⟩ := Set.Infinite.exists_subset_countable_infinite (s := (V ∪ Y.sites)ᶜ) fun h =>
    Set.not_countable_univ (Set.union_compl_self _ ▸ (v.union Y.countable).union h.countable)
  replace u := (Y.countable.union c).union u
  obtain ⟨R, r, d, h⟩ := exists_line (F := 𝓜₀.v.toGround) (u.union v)
  rw [Set.disjoint_union_left] at d
  exact ⟨_, R, ⟨u, r, le_sup_left, inf.mono (by grind), d.1⟩,
    ((off.symm.union_left (Set.disjoint_compl_left_iff_subset.2 sub)).union_left (by grind)).union_left d.2.symm, h⟩

theorem _root_.SteinbergForms.Crossing.Spread.Bundle.nought {y t} (b : W.Bundle y v t S) : W.Bundle { y with rel := ⊤ } v (fun _ => ⊤) S :=
  ⟨b.whole.zero, by simpa [Cyc.at'] using b.part.zero, by simp, b.sites, fun _ => Class.top _⟩

theorem value_sub (k ξ) : value B (B.y k) ξ - value B { B.y k with rel := ⊤ } ξ = (B.y k).frame.unit * ξ.1 k := by simp [value, coords_zero (B.isBundle k), coords_basis]

theorem eventually_counts (v) : ∀ᶠ d in atTop, ∀ (q) [NeZero q], ∃ b, ∀ {T Z} (A : Acting T q Y Z), X.o.HasModels X.f X.P A → S ⊆ T →
    W.Counts S Y map Z q v d (X.vector A d) ∧ ‖(X.vector A d).1‖ ≤ b := by
  obtain ⟨u, basis, large⟩ := (X.term_spec.and (eventually_ge_atTop v)).exists
  filter_upwards [show ∀ᶠ d in atTop, ∃ ω, _ ∧ Nonempty (X.Starts d u ω) from X.μ.eventually_starts ..] with d ⟨ω, m, ⟨s⟩⟩ q _
  refine ⟨‖fun k => 2 * (∫ g, |e g| * ((std n d).most q + 1)) / (B.y k).frame.unit‖, fun {T Z} A has sub => ?_⟩
  obtain ⟨U, R, room, off, line⟩ := X.exists_room A.countable X.holds.countable sub X.off
  obtain ⟨ℓ, rfl⟩ := line ω m
  have c := (X.counts has ℓ room off s basis).1
  have le {y t} (b : W.Bundle y u t S) : |value B y (X.vector A d)| ≤ ∫ g, |e g| * ((std n d).most q + 1) :=
    let ⟨x, has, eq⟩ := c y t b
    eq ▸ norm_integral_le_of_norm_le (f := fun g => e g * x g) (X.int.abs.mul_const ((std n d).most q + 1)) (.of_forall fun g => by
      grw [Real.norm_eq_abs, abs_mul, (X.continuous A.hasCut b (s.big.trans_eq (Divisor.deg_std _)) has).2 g])
  refine ⟨fun y t b => c y t (b.larger large), (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun k => le_trans ?_ ((le_abs_self _).trans (norm_le_pi_norm (G := fun _ => ℝ) _ k))⟩
  rw [le_div_iff₀' (B.y k).frame.unit_pos]
  simpa [value_sub, abs_of_pos (B.y k).frame.unit_pos, two_mul] using (abs_sub ..).trans (add_le_add (le (basis k)) (le (basis k).nought))

include X in
theorem eventually_unique : ∃ v, ∀ {d q} [NeZero q] {Z ξ ξ'}, Y.HasCut Z q → W.Counts S Y map Z q v d ξ → W.Counts S Y map Z q v d ξ' → ξ.1 = ξ'.1 := by
  refine X.term_spec.exists.imp fun v basis => @fun d q _ Z ξ ξ' cut h h' => funext fun k => mul_left_cancel₀ (B.y k).frame.unit_pos.ne' ?_
  have eq {y t} (b : W.Bundle y v t S) : value B y ξ = value B y ξ' := by
    obtain ⟨⟨x, has, a⟩, x', has', b⟩ := And.intro (h y t b) (h' y t b)
    rw [← a, ← b]; congr! 3 with g
    obtain ⟨_, _, p, r, -⟩ := has g
    exact tendsto_nhds_unique (Presented.tendsto_far ⟨fun _ => cut, _, p, r⟩ (has g)) (Presented.tendsto_far ⟨fun _ => cut, _, p, r⟩ (has' g))
  rw [← value_sub, ← value_sub, eq (basis k), eq (basis k).nought]

theorem exists_pairing : ∃ d₀, ∀ {d : Bool → Width} {T : Bool → _} {q : Bool → ℕ} [∀ c, NeZero (q c)] {Z : Bool → _} (A : ∀ c, Acting (T c) (q c) Y (Z c)),
    (∀ c, d₀ ≤ d c ∧ X.o.HasModels X.f X.P (A c) ∧ S ⊆ T c) → (T true)ᶜ ⊆ T false → ∃ w : Bool → Width, Nonempty (X.o.Pairing B.𝒰 e Z q (std n <| w ·)
      (Y.unit ^ 2 * ∑ a, ∑ b, (X.vector (A true) (d true)).1 a * B.matrix⁻¹ a b * (X.vector (A false) (d false)).1 b)) := by
  obtain ⟨v, basis⟩ := X.term_spec.exists
  refine (eventually_atTop.1 (show ∀ᶠ d in atTop, ∃ ω, _ ∧ Nonempty (X.Starts d v ω) from X.μ.eventually_starts ..)).imp fun d₀ k d T q _ Z A h rings => ?_
  choose le has sub using h
  obtain ⟨U, R, apart, h⟩ : ∃ U R : Bool → Set Site, Disjoint ((U true ∪ R true) \ Y.sites) (U false ∪ R false) ∧ ∀ c, Room (T c) (U c) (R c) Y ∧ Disjoint (U c ∪ R c) S ∧
      ∀ ω : Width, (∀ a, ω a ∈ Set.Icc 1 2) → ∃ ℓ : Line 𝓜₀.v.toGround (R c), ℓ.ω = ω := by
    obtain ⟨U, R, room, off, line⟩ := X.exists_room (A true).countable (X.holds.countable.union (A false).countable) (Set.union_subset (sub _) (Set.compl_subset_comm.1 rings))
      (X.off.union_left (Set.disjoint_compl_left_iff_subset.2 (A false).action.le))
    obtain ⟨U', R', room', off', line'⟩ := X.exists_room (A false).countable (X.holds.countable.union ((room.countable.union room.countable').mono (Set.sdiff_subset (t := Y.sites))))
      (Set.union_subset (sub _) (Set.sdiff_subset.trans (Set.disjoint_compl_right_iff_subset.1 (off.mono_right le_sup_right)))) (X.off.union_left Set.disjoint_sdiff_left)
    exact ⟨(cond · U U'), (cond · R R'), off'.symm.mono_left le_sup_right, Bool.rec ⟨room', off'.mono_right le_sup_left, line'⟩ ⟨room, off.mono_right le_sup_left, line⟩⟩
  choose room off line using h
  have (c : Bool) : ∃ ℓ : Line 𝓜₀.v.toGround (R c), Nonempty (X.Starts (d c) v ℓ.ω) := let ⟨ω, m, s⟩ := k _ (le c); by obtain ⟨ℓ, rfl⟩ := line c ω m; exact ⟨ℓ, s⟩
  choose ℓ s using this
  replace s (c) := (s c).some
  obtain ⟨π, few, fix, away⟩ := exists_away (V := (S ∪ ⋃ c, U c ∪ R c) \ Y.sites) Y.countable
    ((X.holds.countable.union (Set.countable_iUnion fun c => (room c).countable.union (room c).countable')).mono Set.sdiff_subset) Set.disjoint_sdiff_right
  have keep (c s) (m : s ∈ U c ∪ R c) (o) := fix s ⟨.inr (Set.mem_iUnion_of_mem c m), o⟩
  obtain ⟨box, h⟩ := X.exists_pair (π := (cond · 1 π)) has ℓ room (s · |>.wide true) off (Bool.rec few (by simp))
    (Bool.rec (fun s m => m.elim (fun m => fix s ⟨.inl m, Set.disjoint_left.1 X.off m⟩) fun m => keep _ s (.inr m) ((room _).inside m).2) (by simp)) (by
      refine .mono (a := _) (b := U true ∪ R true) (d := π '' (U false ∪ R false)) (by simp)
        (Set.union_subset (Set.image_mono le_sup_left) fun s m => ⟨s, .inr m, keep _ s (.inr m) ((room _).inside m).2⟩) (Set.disjoint_right.2 ?_)
      rintro _ ⟨s, m, rfl⟩ k
      have a := keep _ _ k; have b := keep _ _ m; have c (m : π s ∈ _) := Set.disjoint_right.1 away m; have d := Set.disjoint_right.1 apart m
      simp only [π.injective.eq_iff, π.injective.mem_set_image] at a c
      by_cases y : s ∈ Y.sites
      exacts [c y ((a (c y)).symm ▸ y), d ⟨b y ▸ k, y⟩])
  refine ⟨fun c => ((s c).weight true ·), A, ℓ, room, three, (s · |>.wide true), long, π, few, fun c s m => keep c s (m.imp_left fun m => (room c).sub (.inr m))
    (m.elim (mt ((A c).action.le ·)) ((room c).inside · |>.2)), away, apart.mono (show _ ⊆ (U true ∪ R true) \ Y.sites from fun s m => ⟨m.imp_left fun m => (room _).sub (.inr m),
      m.elim (mt ((A _).action.le ·)) ((room _).inside · |>.2)⟩) (Set.union_subset_union_left _ (le_sup_right.trans (room _).sub)), box, _, _, fun β slim _ => (h β slim).2, ?_⟩
  have lim (c k) := ((X.counts (has c) (ℓ c) (room c) (off c) (s c) basis).2 k).comp (tendsto_eval_pi (fun _ => nested 𝔾c.thin) c)
  convert tendsto_finsetSum .univ fun a _ => tendsto_finsetSum .univ fun b _ => ((lim true a).mul_const (B.matrix⁻¹ a b)).mul (lim false b) using 2 <;>
    simp only [Finset.sum_div, Finset.mul_sum, Fintype.prod_bool, Function.comp] <;> congr! 2 <;> ring

end Scene
end SteinbergForms.Crossing.Spread

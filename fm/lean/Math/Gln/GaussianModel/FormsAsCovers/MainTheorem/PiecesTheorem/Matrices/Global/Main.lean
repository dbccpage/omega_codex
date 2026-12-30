import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.TwistStableSpan
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.GenericClosure
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.Global.BoundedSubspaces
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.WordRanks
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.CellPacking
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.SheafHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.FixedFunctions.ScalarJets

noncomputable section
namespace FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over RamanujanBound NearSectionPair
open FormsAsCovers.Summit.Products (xs relLength_nonneg relLength_map_le₂)
open Free (act act_act act_lim)

local notation "I" => ℕ × ℕ × ℕ

variable {F Ω P ι κ : Type} [OpField F] [OpField Ω] [Divisors P] {d k : ℕ} {X : Model P d} {Y : X.Over} {H : (convex P).Convex} [Consts Y.C F] {M : Y.Mod H} [Fintype ι] [Fintype κ]
  {S : Exchange Y.C F} (T : NearSectionPair H S) (L : Flat fun _ => M) {a o : Deg H} {u v w : ℝ × ℝ} {U V : Set Site} {φ : F →ₒ Ω} {𝒪 : Order Y.C F}

namespace NearSectionPair

def room (c : U.Countable) : T.Room := ⟨(T.free '' Uᶜ)ᶜ, (T.off_free.mono_left (Set.image_subset_range ..)).subset_compl_left, (exists_avoid c).choose.trans T.free,
  Set.range_subset_iff.2 fun t => not_not.2 ⟨_, (exists_avoid c).choose_spec.notMem_of_mem_left ⟨t, rfl⟩, rfl⟩⟩

theorem fresh_move (c : U.Countable) {a b : Deg H} {s : I → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec ↑(b - a)) (k : IsConvex (b - a).1) (off : Lies Uᶜ s) : (T.room c).Fresh a b (QuaternionForms.move T.free s) :=
  have m : ∀ q, QuaternionForms.move T.free s q ∈ _ := (exists_move_eq T.free s).elim fun g e => e ▸ fun q => Y.hasSwaps.copy g (m q)
  ⟨m, (lies_move _ off).mono (compl_compl _).ge, Free.seq_mem m k⟩

structure Ample (a : Deg H) : Prop where
  generates {w : ℝ × ℝ} : 0 ≤ w → T.Generates L (a + T.deg w)
  onto {u v : ℝ × ℝ} {x : Subring.center Y.Ring} {δ b : Deg H} : Products.Lat.Divides Y ![1, x] (T.deg u) δ → 0 ≤ u → u ≤ v → a + T.deg v + T.deg u = b →
    ⨆ j, (act L (a + T.deg v) b (Y.steady (![1, x] j))).range = ⊤

def Above (o a : Deg H) : Prop := ∀ᶠ v in 𝓝 0, IsConvex (a - o - T.deg v).1

variable {T L}

theorem Above.isConvex (h : T.Above o a) : IsConvex (a - o).1 := by simpa only [map_zero, sub_zero] using h.self_of_nhds

theorem Room.Fresh.preserves {R : T.Room} {a b s} (h : R.Fresh a b s) (𝒵 : T.Family L fun _ : Unit => o) : Preserves (R.span 𝒵) (b - a) (Y.seq s) := ⟨h.wide, fun _ _ e => (h.of e).keeps⟩

theorem Room.Keeps.preserves {R : T.Room} {𝒵 : T.Family L fun _ : Unit => o} {z} (h : R.Keeps 𝒵 u z) : Preserves (R.span 𝒵) (T.deg u) z := ⟨h.mem, fun _ _ => h.keeps⟩

theorem Room.preserves_scalar (R : T.Room) (𝒵 : T.Family L fun _ : Unit => o) ⦃g : Deg H⦄ ⦃x : Subring.center Y.Ring⦄ (m : x.1 ∈ Y.all.sec g) : Preserves (R.span 𝒵) g (Y.steady x) :=
  ⟨steady_mem m, fun _ _ e => Room.Fresh.keeps ⟨fun _ => e ▸ m, .of_fixed fun g => funext fun _ => smul_center g x, e ▸ steady_mem m⟩⟩

theorem _root_.FormsAsCovers.Summit.Prime.Yoneda.mass_pi {N : ι → Type} [∀ i, AddCommGroup (N i)] [∀ i, Module Fᵐᵒᵖ (N i)] [∀ i, Module.Finite Fᵐᵒᵖ (N i)] (A : ∀ i, Submodule Fᵐᵒᵖ (N i)) :
    mass (.pi .univ A) = ∑ i, mass (A i) := by
  rw [mass, ← Submodule.pi_univ_bot, Rk.pi]; exact ENNReal.toReal_sum fun _ _ => ne_top_of_le_ne_top (Rk_ne_top Module.Finite.fg_top ⊥) (Rk.mono_left le_top)

theorem Spans.grows_of [DecidableEq κ] {c : κ → Deg H} (h : T.Spans L c) {σ : κ → ℝ} (size : ∀ r, Tendsto (fun n : ℕ => dim M (c r + T.deg (n, n)) / n ^ 2) atTop (𝓝 (σ r))) {N r}
    (k : T.IsKept L c N) (t : Tendsto (fun n : ℕ => mass (N (n, n)) / n ^ 2) atTop (𝓝 r)) : Grows (mass <| N ·) r := by
  replace size := tendsto_finsetSum .univ fun r _ => size r
  simp only [← Finset.sum_div, ← Rk_rows L] at size
  have k := (h.grows (N := fun _ => ⊥) (r := ∑ r, σ r) (fun _ _ _ _ => by simp) (by simpa [total, mass] using size)).sub
    (h.grows (r := ∑ r, σ r - r) k (by simpa only [sub_div] using! size.sub t))
  rw [sub_sub_cancel] at k; exact Tendsto.congr (fun _ => by simp [mass]) k

theorem HasPencils.ample [NeZero d] (h : T.HasPencils) {E : Y.Sheaf H} (tidy : E.IsTidy (CategoryTheory.CategoryStruct.id E.M)) (big : X.IsBig H) (L : Flat fun _ => E.M)
    (c : IsConvex (a - T.deg 1).1) : T.Ample L a := by
  refine ⟨fun p => h.generates (v := 1) tidy big L one_pos one_pos (add_sub_right_comm a .. ▸ c.add (T.isConvex p)), fun {u v x δ b} div p l e => top_unique fun y _ => ?_⟩
  obtain ⟨y, rfl⟩ := L.lim_surjective y
  have k := eq_sub_of_add_eq' e
  have spans := div.spans (a := a + T.deg v) E.regular (by
    rw [one_smul, add_sub_assoc, ← map_sub]; exact (sub_add_cancel a _ ▸ c.add (T.isConvex zero_le_one) : IsConvex a.1).add (T.isConvex (sub_nonneg.2 l))) (T.isConvex p) e
  have : ∀ q, ∃ z : Fin 2 → _, ∑ j, mul E.M (a + T.deg v) b (![1, x] j) (z j) = y q := fun q => by
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, e⟩ := Submodule.mem_sup.1 ((spans.ge.trans (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩))) (Submodule.mem_top (x := y q)))
    exact ⟨![u, w], by rw [k] at e; exact (Fin.sum_univ_two _).trans e⟩
  choose z sum using this
  rw [← funext sum, ← Finset.sum_fn, map_sum]
  exact Submodule.sum_mem_iSup fun j => ⟨_, act_lim L (fun _ => k ▸ div.mem j) (k ▸ steady_mem (div.mem j)) _⟩

theorem onto_mul {a b c : Deg H} {x : ι → _} {y : κ → _} (p : ∀ j, x j ∈ Y.wideSec ↑(b - a)) (q : ∀ j, y j ∈ Y.wideSec ↑(c - b)) (ex : ⨆ j, (act L a b (x j)).range = ⊤)
    (ey : ⨆ j, (act L b c (y j)).range = ⊤) : ⨆ j : κ × ι, (act L a c (y j.1 * x j.2)).range = ⊤ := by
  rw [← ey, iSup_prod]
  refine iSup_congr fun i => ?_
  rw [← Submodule.map_top, ← ex, Submodule.map_iSup]
  exact iSup_congr fun j => .trans (congrArg _ (LinearMap.ext fun _ => (act_act L (p j) (q i) _).symm)) (LinearMap.range_comp ..)

theorem Ample.self (h : T.Ample L a) : T.Generates L a := by simpa using h.generates le_rfl

theorem Ample.exists_sited [Serves Y.C F] (h : T.Ample L a) (𝒪) (p : 0 ≤ w) : ∃ l, Nonempty (T.Sited L 𝒪 (a + T.deg w) l) :=
  (exists_nat_ge (dim M (a + T.deg w + T.deg 1))).imp fun _ l => ((h.generates p).nonempty_frame 𝒪 fun _ lt => ⟨1, by simpa [area] using l.trans lt.le⟩).elim nonempty_sited

theorem Trivial.Jets.commutes [Serves Y.C F] {R : T.Trivial L} (even : T.IsEven L) {f z} (h : R.Jets u f z) (on : Lies T.reserved z)
    (comm : ∀ ⦃v w y⦄, Lies U y → y ∈ Y.wideSec (T.deg (w - v)) → ∀ x, act L (T.deg (v + u)) (T.deg (w + u)) y (f (T.deg v) _ x) = f (T.deg w) _ (act L _ _ y x)) :
    (R.plane even).Commutes U u z := ⟨h.1, h.poly, on, by
  rintro v _ p rfl x
  exact ⟨f _ _ x, fun w y l o m => (congrArg (R.κ _) (comm o m x)).trans (h.2 (p.trans l) rfl _)⟩⟩

end NearSectionPair

namespace Plane
variable {T L} (W : Plane S φ T.reserved)

structure Pencil (u : ℝ × ℝ) where
  x : Subring.center Y.Ring
  divides : Products.Lat.Divides Y ![1, x] (T.deg u) ↑((d + 1 : ℝ) ^ 2 • T.deg u)
  z : Up F
  commutes : W.Commutes .univ u z
  dvd : ∃ n ∈ Y.wideSec 0, up T.ι z * n = Y.steady x
  ratio : ∀ η > (0 : ℝ), ∃ (σ β : I → Y.Ring) (z : Up F), (∀ q, σ q ∈ Y.all.sec (T.deg (η, η)) ∧ β q ∈ Y.all.sec (T.deg (η, η))) ∧ (IsUnit (Y.seq β) ∧ Y.seq β ∈ Y.wideSec 0) ∧
    S.IsMirrored (QuaternionForms.move T.free z) ∧ Y.seq σ * up T.ι z = Y.seq β * Y.steady x
  unit : IsUnit (up T.ι z)

def HasPencils : Prop := ∀ ⦃t : ℚ⦄, 0 < t → Nonempty (W.Pencil (t, 0) × W.Pencil (0, t))

variable {W} [Serves Y.C F] {R : T.Room} {𝒵 : T.Family L fun _ : Unit => o}

omit [Serves Y.C F] in
theorem Commutes.mono {z} (h : W.Commutes V u z) (l : U ⊆ V) : W.Commutes U u z := ⟨h.1, h.2, h.3, fun p e x => (h.out p e x).imp fun _ k _ _ a b => k a (b.mono l)⟩

theorem IsStable.keeps (h : W.IsStable V 𝒵) {z} (c : W.Commutes V u z) : R.Keeps 𝒵 u (up T.ι z) :=
  ⟨c.nonneg, T.poly_mem c.nonneg c.poly, (up T.ι).lies_iff.2 (c.lies.mono R.le), fun _ => @h _ _ c _⟩

theorem IsStable.one (h : W.IsStable V 𝒵) (p : 0 ≤ u) : R.Keeps 𝒵 u 1 := map_one (up T.ι) ▸ h.keeps (W.commutes_one p)

omit [Serves Y.C F] in
theorem Pencil.splits (h : W.Pencil u) (c : U.Countable) : (T.room c).Splits u := ⟨h.commutes.nonneg, h.x, h.divides, fun V count η pos => by
  obtain ⟨σ, β, z, m, ⟨unit, narrow⟩, mirrored, e⟩ := h.ratio η pos
  obtain ⟨g, off⟩ := exists_copy_off ((σ, β), z) (c.union (count.preimage T.free.injective))
  obtain ⟨f, eq⟩ := exists_move_eq T.free (g • ((σ, β), z))
  have a : QuaternionForms.move T.free (g • σ) = f • g • σ := (map_move T.free (·.1.1) (fun _ _ => rfl) (g • ((σ, β), z))).symm.trans (congrArg (·.1.1) eq)
  have b : QuaternionForms.move T.free (g • β) = f • g • β := (map_move T.free (·.1.2) (fun _ _ => rfl) (g • ((σ, β), z))).symm.trans (congrArg (·.1.2) eq)
  have t : QuaternionForms.move T.free (g • z) = f • g • z := (map_move T.free (·.2) (fun _ _ => rfl) (g • ((σ, β), z))).symm.trans (congrArg (·.2) eq)
  simp only [Prod.smul_mk, lies_prod, Set.compl_union] at off
  have far : T.free '' (Uᶜ ∩ (T.free ⁻¹' V)ᶜ) ⊆ Vᶜ := Set.image_subset_iff.2 Set.inter_subset_right
  have fresh {s : I → Y.Ring} (m : ∀ q, s q ∈ Y.all.sec (T.deg (η, η))) := T.fresh_move c (a := 0) (b := T.deg (η, η)) (s := g • s)
    (by rw [sub_zero]; exact (Y.hasSwaps.copy g <| m ·)) (by rw [sub_zero]; exact T.isConvex ⟨pos.le, pos.le⟩)
  refine ⟨_, _, QuaternionForms.move T.free (g • z), fresh (m · |>.1) (off.1.1.mono Set.inter_subset_left), fresh (m · |>.2) (off.1.2.mono Set.inter_subset_left),
    lies_prod.2 ⟨(lies_move _ off.1.1).mono far, (lies_move _ off.1.2).mono far⟩, ?_, ⟨g⁻¹.viaEmbedding T.free,
    fun _ m => g⁻¹.viaEmbedding_apply_of_notMem _ _ (T.off_free.notMem_of_mem_right m), by rwa [← move_smul T.free (g⁻¹.viaEmbedding_apply T.free · |>.symm), inv_smul_smul]⟩,
    (lies_move _ off.2).mono fun _ m => not_or.2 ⟨not_not.2 (Set.image_mono Set.inter_subset_left m), far m⟩, ?_⟩
  · rw [b, ← mul_smul, seq_smul]; exact ⟨unit.map (MulSemiringAction.toRingHom 𝔖 _ _), smul_mem_wideSec (Divisors.unit_mem (zero_mem _)) _ narrow⟩
  simp only [a, b, t, ← mul_smul]
  rw [seq_smul, seq_smul, map_smul, ← smul_mul', e, smul_mul', steady_apply, ← seq_smul _ fun _ => h.x.1]
  exact congrArg _ (congrArg Y.seq (funext fun _ => smul_center ..))⟩

theorem Pencil.exists_onto (h : W.Pencil u) (stable : W.IsStable V 𝒵) : ∃ z : Fin 2 → _, (∀ j, R.Keeps 𝒵 u (z j)) ∧
    ∀ ⦃a v b⦄, T.Ample L a → u ≤ v → a + T.deg v + T.deg u = b → ⨆ j, (Free.act L (a + T.deg v) b (z j)).range = ⊤ := by
  obtain ⟨n, m, e⟩ := h.dvd
  refine ⟨![1, up T.ι h.z], Fin.forall_fin_two.2 ⟨stable.one h.commutes.nonneg, stable.keeps (h.commutes.mono le_top)⟩, fun a v b k l eq =>
    top_unique ((k.onto h.divides h.commutes.nonneg l eq).ge.trans (iSup_mono (Fin.forall_fin_two.2 ⟨by simp, ?_⟩)))⟩
  rintro _ ⟨x, rfl⟩
  exact ⟨Free.act L _ _ n x, (Free.act_act L (by simpa using m) (eq_sub_of_add_eq' eq ▸ T.poly_mem h.commutes.nonneg h.commutes.poly) x).trans (congrArg (Free.act L _ _ · x) e)⟩

namespace HasPencils
variable (h : W.HasPencils) {b : ι → Deg H} {c : κ → Deg H}
include h

omit [Serves Y.C F] in
theorem nat {n : ℕ} (p : 0 < n) : Nonempty (W.Pencil (n, 0) × W.Pencil (0, n)) := Rat.cast_natCast (α := ℝ) n ▸ h (Nat.cast_pos.2 p)

theorem doubles (stable : W.IsStable V 𝒵) (ample : ∀ r, T.Ample L (c r)) : R.Doubles 𝒵 c := fun n pos => by
  obtain ⟨p, q⟩ := h.nat pos
  obtain ⟨⟨x, a, ex⟩, y, b, ey⟩ := And.intro (p.exists_onto (R := R) stable) (q.exists_onto (R := R) stable)
  have sum : (((n : ℝ), (0 : ℝ)) + ((0 : ℝ), (n : ℝ))) = ((n : ℝ), (n : ℝ)) := by simp
  refine ⟨fun j => y j.1 * x j.2, fun j => sum ▸ ⟨add_nonneg (a 0).1 (b 0).1, by rw [add_comm, map_add]; exact Y.wide.mul (b _).2 (a _).2, (lying _ _).mul_mem (b _).3 (a _).3, fun z m k => ?_⟩,
    fun r => onto_mul (b := c r + T.deg (((n : ℝ), (n : ℝ)) + ((n : ℝ), (0 : ℝ)))) (a · |>.wide) (fun j => (b j).wide (by rw [← sum]; simp only [map_add]; abel))
      (ex (ample r) ⟨le_rfl, n.cast_nonneg⟩ (by rw [map_add, add_assoc])) (ey (ample r) (by simp) (by simp only [add_assoc, ← map_add, sum]))⟩
  rw [← add_assoc]
  exact Set.mem_of_eq_of_mem (funext fun _ => (Free.act_act L (a j.2).wide (b j.1).wide _).symm) ((b j.1).out (add_nonneg z (a 0).1) _ ((a j.2).out z m k))

omit [Serves Y.C F] in
theorem doubling (ample : T.Ample L a) : T.Doubling L a := fun n pos => by
  obtain ⟨p, q⟩ := h.nat pos
  have x : a + T.deg (n, n) + T.deg (n, 0) = a + T.deg (2 * n, n) := by rw [add_assoc, ← map_add]; simp [two_mul]
  have y : a + T.deg (2 * n, n) + T.deg (0, n) = a + T.deg (↑(2 * n), ↑(2 * n)) := by rw [add_assoc, ← map_add]; simp [two_mul]
  refine ⟨fun j => ![1, q.x] j.1 * ![1, p.x] j.2, fun j => Y.sec_le (le_of_eq (by rw [← Submodule.coe_add, ← map_add]; simp)) (Y.all.mul (q.divides.mem _) (p.divides.mem _)), ?_⟩
  simp only [Subring.coe_mul, RingHom.map_mul]
  exact onto_mul (b := a + T.deg (2 * n, n)) (x := fun j => Y.steady (![1, p.x] j)) (y := fun j => Y.steady (![1, q.x] j)) (fun j => by rw [← eq_sub_of_add_eq' x]; exact steady_mem (p.divides.mem j))
    (fun j => by rw [← eq_sub_of_add_eq' y]; exact steady_mem (q.divides.mem j))
    (ample.onto p.divides p.commutes.nonneg ⟨le_rfl, n.cast_nonneg⟩ x) (ample.onto q.divides q.commutes.nonneg (by simp) y)

omit [Serves Y.C F] in
theorem spans [DecidableEq κ] (ample : ∀ r, T.Ample L (c r)) : T.Spans L c := by
  have k {u} (p : W.Pencil u) (l : u ≤ 1) : T.Steps L c u := ⟨p.x, p.divides.mem 1, fun v z r m => by
    obtain ⟨_, ⟨x, rfl⟩, _, ⟨y, rfl⟩, e⟩ := Submodule.mem_sup.1 ((((ample r).onto (b := c r + T.deg (v + u)) p.divides p.commutes.nonneg (l.trans z) (by rw [map_add, add_assoc])).ge.trans
      (iSup_le (Fin.forall_fin_two.2 ⟨le_sup_left, le_sup_right⟩))) (Submodule.mem_top (x := m)))
    exact ⟨x, y, by simpa using e⟩⟩
  obtain ⟨p, q⟩ := Nat.cast_one (R := ℝ) ▸ h.nat one_pos
  exact ⟨k p ⟨le_rfl, zero_le_one⟩, k q ⟨zero_le_one, le_rfl⟩⟩

variable (clears : T.Clears) (count : U.Countable) {A : T.Sited L 𝒪 o k} {Z : Submodule (Up W.E)ᵐᵒᵖ ((Σ _ : Unit, Fin k) → Up W.E)} (same : W.Matches (fun _ => A.1) 𝒵 Z)
  (stable : W.IsStable V 𝒵) (keeps : ∀ z : Up W.E, Lies (T.free '' Uᶜ) z → ∀ x ∈ Z, z • x ∈ Z) {l : κ → ℕ} (B : ∀ r, T.Sited L 𝒪 (c r) (l r)) {f : κ → ι → I → Y.Ring}
  (fresh : ∀ r j, (T.room count).Fresh (b j) (c r) (f r j))
include clears same stable keeps

theorem tendsto_image (above : ∀ j, T.Above o (b j)) (ample : ∀ r, T.Ample L (c r) ∧ IsConvex (c r - o).1) :
    Tendsto (fun n : ℕ => mass (Room.image 𝒵 fresh (n, n)) / n ^ 2) atTop (𝓝 (mass (Room.hull A.1 (B · |>.1) Z fresh))) := by
  have t : Tendsto (fun δ : ℝ => ((d + 1 : ℝ) ^ 2 + 2) • (δ, δ)) (𝓝 0) (𝓝 0) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨m, above⟩ := ((t.comp tendsto_one_div_add_atTop_nhds_zero_nat).eventually (eventually_all.2 above)).exists
  obtain ⟨p, q⟩ := h (t := 1 / (m + 1)) (by positivity)
  refine Room.tendsto_image _ fresh same clears stable.one (h.doubles stable (ample · |>.1)) (fun r => clears.faithful (ample r).1.self (B r).1 W) (ample · |>.1.self) fun n => ?_
  have z : 0 ≤ ((n : ℝ), (n : ℝ)) := and_self_iff.2 n.cast_nonneg
  choose l C using fun r => (ample r).1.exists_sited 𝒪 z
  exact ⟨l, _, Room.hull_le (ψ := (up W.j).toRingHom) (A := A) (Z := Z) B W clears fresh (by positivity) ⟨p.splits count, q.splits count⟩ (by push_cast; exact above) (ample · |>.2) 
    (fun _ k => keeps _ ((up W.j).lies_iff.2 (k.mono (compl_compl _).le)))
    (fun w p r => ⟨(ample r).1.generates p, (ample r).1.exists_sited 𝒪 p⟩) z (C · |>.some)⟩

theorem exists_rate (above : T.Above o a) (ample : T.Ample L a) : ∃ σ, Tendsto (fun n : ℕ => xs ⊤ ((T.room count).span 𝒵 (a + T.deg (n, n))) / n ^ 2) atTop (𝓝 σ) := by
  obtain ⟨l, ⟨B⟩⟩ : ∃ l, Nonempty (T.Sited L 𝒪 a l) := by simpa using ample.exists_sited 𝒪 le_rfl
  have one : (T.room count).Fresh a a 1 := Room.fresh_one le_rfl (by simp)
  refine ⟨_, ((ample.self.tendsto_dim B.1).sub (h.tendsto_image clears count same stable keeps (fun _ : Unit => B) (fun _ (_ : Unit) => one) (fun _ => above)
    fun _ => ⟨ample, above.isConvex⟩)).congr fun n => ?_⟩
  rw [← sub_div, relLength_eq_mass_sup_sub, top_sup_eq, Room.image, show push L _ _ = .id from LinearMap.ext fun x => funext fun _ => by
    rw [push_apply, Fintype.sum_unique, one.lim, RingHom.map_one, Free.act_one]; rfl, Submodule.map_id, mass_pi, Fintype.sum_unique]
  exact congrArg (fun r => (r - _) / _) (tendsto_nhds_unique tendsto_const_nhds (L.tendsto_dim _))

theorem grows (above : ∀ j, T.Above o (b j) ∧ T.Ample L (b j)) (ample : ∀ r, T.Ample L (c r) ∧ IsConvex (c r - o).1) :
    Grows (fun v => mass ((Submodule.pi .univ fun j => T.generic ((T.room count).span 𝒵) (b j + T.deg v)).map (push L (fun r j => (fresh r j).free.maps M) v)))
      (mass (Room.hull A.1 (B · |>.1) Z fresh)) := by
  classical
  choose σ rate using fun j => h.exists_rate clears count same stable keeps (above j).1 (above j).2
  have kept := (T.room count).preserves_scalar 𝒵
  have t := h.tendsto_image clears count same stable keeps B fresh (above · |>.1) ample
  have u := t.add (tendsto_finsetSum .univ fun j _ => tendsto_generic kept (h.doubling (above j).2) (rate j))
  simp only [Finset.sum_const_zero, add_zero, ← Finset.sum_div, ← add_div] at u
  have le (v) := Submodule.pi_mono (s := .univ) fun j _ => le_generic (T := T) kept (b j + T.deg v)
  refine (h.spans (ample · |>.1)).grows_of (fun r => (ample r).1.self.tendsto_dim (B r).1) ?_ (tendsto_of_tendsto_of_tendsto_of_le_of_le t u
    (fun _ => div_le_div_of_nonneg_right (mass_mono (Submodule.map_mono (le _))) (sq_nonneg _)) fun n => div_le_div_of_nonneg_right (sub_le_iff_le_add'.1 ?_) (sq_nonneg _))
  · rintro v w z m _ ⟨_, ⟨x, k, rfl⟩, rfl⟩
    refine ⟨fun j => Free.act L _ _ (Y.steady z) (x j), fun j _ => (kept m).generic.2 (by simp) (k j trivial), funext fun r => ?_⟩
    rw [on_scalar, push_apply, push_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(fresh r j).lim, (fresh r j).lim, Free.act_act L (steady_mem (by simpa using m)) (fresh r j).mem, Free.act_act L (fresh r j).mem (steady_mem (by simpa using m)), (commute_steady z _).eq]
  refine (mass_sub (Submodule.map_mono (le _))).trans_le ((relLength_map_le₂ ..).trans_eq ((mass_sub (le _)).symm.trans ?_))
  rw [mass_pi, mass_pi, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => mass_sub (le_generic kept _)

end FormsAsCovers.Summit.Prime.Yoneda.Plane.HasPencils

import Gln.Reciprocity.FontaineMazur.Local.Transport.FrobeniusBound
import Gln.Reciprocity.FontaineMazur.Local.Transport.Coordinates
import Gln.Reciprocity.FontaineMazur.Local.Transport.BoxesRealDigits

noncomputable section

open NumberField Real Filter MeasureTheory Function FontaineMazurTheory.Boxes FontaineMazurTheory.Fine FontaineMazurTheory.Traces

namespace FontaineMazurTheory.Local.Transport

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] {T : Tower K Ω G} {q : ℕ} {B : Base} {r w : ℕ}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic} {C : ℕ → Type} [∀ k, AddCommGroup (C k)] [∀ k, Finite (C k)]
  {𝔔 : Ideal (𝓞 Ω)} {s : Situation T.toSites q} {v : T.Place} {N : ℕ → Level Ω} {P : Situation T.toSites q → Prop}
  {j : ℕ → ℕ} {ε : ℝ} {D : Radii B}

open scoped Matrix ComplexOrder Polynomial

theorem mul_eq_zero_of_normal {A X : Matrix (Fin r) (Fin r) ℂ} (normal : Aᴴ * A = A * Aᴴ) {n : ℕ} (h : A ^ (n + 1) * X = 0) :
    A * X = 0 := by
  induction n generalizing X with
  | zero => simpa using h
  | succ n ih =>
    have := ih (X := A * X) (by rwa [← mul_assoc, ← pow_succ])
    rwa [← Matrix.conjTranspose_mul_self_mul_eq_zero, normal, Matrix.self_mul_conjTranspose_mul_eq_zero, ← mul_assoc,
      Matrix.conjTranspose_mul_self_mul_eq_zero] at this

theorem exists_projection {I : Type} (A : I → Matrix (Fin r) (Fin r) ℂ) (normal : ∀ g, (A g)ᴴ * A g = A g * (A g)ᴴ)
    {H : Set I} (ne : H.Nonempty) (n : ℕ) {W : Submodule ℂ (Fin r → ℂ)} (le : ∀ x, (∀ g ∈ H, A g *ᵥ x = 0) → x ∈ W) :
    ∃ (X : Matrix (Fin r) (Fin r) ℂ) (t : Set I), t ⊆ H ∧ t.Finite ∧ t.Nonempty ∧ X.rank ≤ Module.finrank ℂ W ∧
      1 - X ∈ Ideal.span ((A · ^ (n + 1)) '' t) := by
  obtain ⟨e, idem, eq⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (Ideal.span ((A · ^ (n + 1)) '' H))
  obtain ⟨t, sub, c, sum⟩ := (Submodule.mem_span_image_iff_exists_fun _).1 (eq.ge (Ideal.subset_span (Set.mem_singleton e)))
  obtain ⟨g, hg⟩ := ne
  refine ⟨1 - e, insert g t, Set.insert_subset hg sub, Set.toFinite _, by simp, Submodule.finrank_mono ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    refine le _ fun g hg => ?_
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (eq.le (Ideal.subset_span ⟨g, hg, rfl⟩))
    dsimp only at hb
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, mul_eq_zero_of_normal (normal g) (n := n), Matrix.zero_mulVec]
    rw [← hb, mul_assoc, idem.mul_one_sub_self, mul_zero]
  · rw [sub_sub_cancel, ← sum]
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Ideal.subset_span ⟨i, .inr i.2, rfl⟩)

variable [∀ k, Module B.Adic (C k)] [∀ s : Situation T.toSites q, s.scale.Moderate C] {Φ : ∀ k, Module.End B.Adic (C k)}
  {y : ∀ k, Pt K → G.points.Point (C k × AdicReg B r k)} {h : ℝ} {Y : ∀ k, Pt K → G.points.Point (AdicReg B r k × RealReg r h k)}
  {ι : InfinitePlace B.E} {U : K → Matrix (Fin r) (Fin r) ℂ} {φ : ℕ → Pt K} {a : 𝓞 B.E} {n : ℕ}

variable (Y j φ) in
def HasCoordinates (per : T.IsFrobeniusPeriod s (fun k => acts k R) 𝔔 Φ y) (E : s.Model G) (c : E.El C)
    (z : E.El (RealReg r h)) : Prop :=
  ∃ m, E.map (fun k => acts k R (T.gal (φ k).sheet)) m = periodMap per E (E.map (fun k => (Φ k ^ j k).toAddMonoidHom) c) ∧
    E.pair m z ∈ E.group fun k => Y k (s.point k * φ k)

namespace FarBoxes

variable (Z : FarBoxes T q w R)

theorem stable_coordinates (centre : T.IsCentre q v 𝔔) (conductor : T.LogConductor) (unitary : ∀ k, U k ∈ Matrix.unitaryGroup (Fin r) ℂ)
    (regular : T.IsRegularFamily N 1 y) (regular' : T.IsRegularFamily Z.level (fun k => precision h k) Y)
    (finer : ∀ k, N k ≤ Z.level k) (period : ∀ s, P s → T.IsFrobeniusPeriod s (fun k => acts k R) 𝔔 Φ y)
    (far : ∀ s, P s → ∀ k, Z.start k ≤ s.u k) (fine : ∀ s, P s → Z.IsFineBox s j ε D ι U Y) (fits : Fits D)
    (le : ∀ᶠ k in atTop, j k + 1 ≤ k) (deep : ∀ᶠ k in atTop, T.rank ^ 2 * log (precision h k) ≤ j k * log q)
    (mem : ∀ k, φ k ∈ localSet (T.kernel v)) (deg : ∀ k, (φ k).u = j k * log q) {g : Pt K} (hg : g ∈ localSet (T.kernel v))
    (one : g.u = log q) :
    ∀ᶠ s in T.stable v N P, ∀ (hs : P s) (E : s.Model G) c, periodMap (period s hs) E c ∈ (Z.system (far s hs) E).box D →
      ∃ z, HasCoordinates j Y φ (period s hs) E c z ∧ HasCoordinates (j · + 1) Y (φ · * g) (period s hs) E c z := by
  have le' : ∀ᶠ k in atTop, j k ≤ k := le.mono fun _ => Nat.le_of_succ_le
  have mem' (k : ℕ) : φ k * g ∈ localSet (T.kernel v) := (T.isLocalKernel v).group.mul_mem (mem k) hg
  have deg' (k : ℕ) : (φ k * g).u = (j k + 1 : ℕ) * log q := by simp [deg, one, add_mul]
  have g0 : 0 ≤ g.u := by rw [one]; positivity
  have above : ∀ i k, j k * log q ≤ (![φ, (φ · * g)] i k).u := by simp [Fin.forall_fin_two, deg, g0]
  refine (centre.transport (P := P) (M := fun k => precision h k) conductor (fun k => bijective_acts k R) (by simp) regular
    ((Z.regular fits).mono finer fun _ => le_rfl) (regular'.mono finer fun _ => le_rfl) ![φ, (φ · * g)]
    (Fin.forall_fin_two.2 ⟨mem, mem'⟩) (fun i k => le_trans (by positivity) (above i k)) (fun i => deep.mono fun k deep => ?_)
    (fun s h => (period s h).toIsPeriod) (fun s h => Z.isBoxFamily (far s h) fits) (fun s h => (fine s h).toIsBoxFamily)
    (fun s h E m z box => (fine s h).lift E (noDigits_eq E z ▸ box))
    fun s hs E => Fin.forall_fin_two.2 ⟨fun m z zero box => ?_, fun m z zero box => ?_⟩).mono fun s move hs E c box => ?_
  · rw [NNReal.coe_natCast, Pt.freq, ← log_le_iff_le_exp (by positivity), log_pow, Nat.cast_pow]
    exact deep.trans (above i k)
  · have := (mem_period_iff (period s hs) E centre le' mem deg).1 zero
    rw [map_zero, map_zero, map_acts_eq_zero] at this
    subst this
    exact ⟨rfl, (fine s hs).graph E deg box⟩
  · have := (mem_period_iff (period s hs) E centre le mem' deg').1 zero
    rw [map_zero, map_zero, map_acts_eq_zero] at this
    subst this
    obtain ⟨act, -, laws⟩ := (fine s hs).exists_act E
    have := (laws (fun k => s.point k * φ k) (fun k => by simp [deg]; positivity) 0 z).2 g g0 (by simp only [mul_assoc]; exact box)
    rw [map_zero] at this
    have := congrArg (act ((exp (w / 2 * g.u) : ℂ)⁻¹ • star (U g.sheet))) ((fine s hs).graph E deg this)
    change (act _ * act _) z = _ at this
    rw [← map_mul, smul_mul_smul_comm, (unitary _).1, inv_mul_cancel₀ (by simp), one_smul, map_one, map_zero] at this
    exact ⟨rfl, this⟩
  · obtain ⟨z, both⟩ := move E c _ 0 (periodMap_mem (period s hs) E centre c) ((Z.mem_box _ E).1 box)
    exact ⟨z, (both 0).imp fun _ => .imp_left (mem_period_iff (period s hs) E centre le' mem deg).1,
      (both 1).imp fun _ => .imp_left (mem_period_iff (period s hs) E centre le mem' deg').1⟩

theorem exists_moved (per : T.IsFrobeniusPeriod s (fun k => acts k R) 𝔔 Φ y) (fine : Z.IsFineBox s j ε D ι U Y)
    (far : ∀ k, Z.start k ≤ s.u k) (E : s.Model G) (fits : Fits D) (fits' : Fits (D + ε • growth q B w - Pi.single ι h))
    (good : (Z.system far E).Good D) (ne : a ≠ 0) (rate : HasRate s.scale j ε) (deg : ∀ k, (φ k).u = j k * log q)
    (nil : ∀ k, (Φ k - algebraMap _ B.Adic a • 1) ^ (n + 1) = 0)
    (stable : ∀ c, periodMap per E c ∈ (Z.system far E).box D →
      periodMap per E (E.map (fun k => (Φ k).toAddMonoidHom) c) ∈ (Z.system far E).box D)
    {t : Set (Pt K)} (some : t.Nonempty) (nonneg : ∀ g ∈ t, 0 ≤ g.u) {X : Matrix (Fin r) (Fin r) ℂ}
    (span : 1 - X ∈ Ideal.span ((fun g => ((exp (w / 2 * g.u) : ℂ) • U g.sheet - B.emb a ι • 1) ^ (n + 1)) '' t))
    (moves : ∀ g ∈ t, ∀ c, periodMap per E c ∈ (Z.system far E).box D →
      ∃ z, HasCoordinates j Y φ per E c z ∧ HasCoordinates (j · + 1) Y (φ · * g) per E c z) :
    ∃ L, E.IsDef L ∧ L ≤ (periodMap per E).range ⊓ (Z.system far E).box D ∧
      (∀ x ∈ L, (fun k => algebraMap _ B.Adic a ^ j k) • x ∈ (Z.system far E).box (D + ε • growth q B w - Pi.single ι h)) ∧
      E.dim ((periodMap per E).range ⊓ (Z.system far E).box D) ≤ E.dim L + len E (r * X.rank * (2 * h)) := by
  obtain ⟨act, rank, laws⟩ := fine.exists_act E
  have above (k : ℕ) : s.u k ≤ (s.point k * φ k).u := by simp [deg]; positivity
  replace laws := laws _ above
  have := fine.isCrudeBox _ above
  set α := algebraMap _ B.Adic a with hα
  let M (i : ℕ) : E.El C →+ E.El C := E.map fun k => ((Φ k - α • 1) ^ i).toAddMonoidHom
  have M_succ (i : ℕ) (c) : M (i + 1) c = E.map (fun k => (Φ k).toAddMonoidHom) (M i c) - (fun _ : ℕ => α) • M i c := by
    rw [← times_apply, times, ← E.sub_map]
    exact (E.map_map _ (by simp [pow_succ']) c).symm
  have M_last (c) : M (n + 1) c = 0 := by simp only [M, nil]; exact E.zero_map c
  have sub {c c' z z'} : HasCoordinates j Y φ per E c z → HasCoordinates j Y φ per E c' z' →
      HasCoordinates j Y φ per E (c - c') (z - z') := fun ⟨m, e, h⟩ ⟨m', e', h'⟩ =>
    ⟨m - m', by simp only [map_sub, e, e'], by simpa only [E.pair_sub_pair] using sub_mem h h'⟩
  have zero {z} : HasCoordinates j Y φ per E 0 z → z = 0 := fun ⟨m, e, h⟩ => by
    rw [map_zero, map_zero, map_acts_eq_zero] at e
    exact fine.graph E deg (e ▸ h)
  have scalar {c z} : HasCoordinates j Y φ per E c z →
      HasCoordinates j Y φ per E ((fun _ : ℕ => α) • c) (act (B.emb a ι • 1) z) := fun ⟨m, e, h⟩ => by
    refine ⟨_, ?_, (laws m z).1 a h⟩
    calc _ = (fun _ : ℕ => α) • E.map (fun k => acts k R (T.gal (φ k).sheet)) m := E.map_comm (fun k => acts_smul k R _ α) m
      _ = _ := by rw [e, ← periodMap_smul]; exact congrArg _ (E.map_comm (by simp) c)
  have key {g c z} (hg : g ∈ t) (box : periodMap per E c ∈ (Z.system far E).box D) (hz : HasCoordinates j Y φ per E c z) (i : ℕ) :
      periodMap per E (M i c) ∈ (Z.system far E).box D ∧
        HasCoordinates j Y φ per E (M i c) (act (((exp (w / 2 * g.u) : ℂ) • U g.sheet - B.emb a ι • 1) ^ i) z) := by
    induction i with
    | zero => rw [show M 0 c = c from E.id_map c, pow_zero, map_one]; exact ⟨box, hz⟩
    | succ i ih =>
      rw [M_succ, pow_succ' _ i, map_mul, map_sub act, map_sub, periodMap_smul]
      refine ⟨sub_mem (stable _ ih.1) ((Z.system far E).const_smul_mem fits a ih.1), sub ?_ (scalar ih.2)⟩
      obtain ⟨z', same, m, e, mem⟩ := moves g hg _ ih.1
      obtain rfl := sub_eq_zero.1 (zero (sub_self (M i c) ▸ sub same ih.2))
      refine ⟨_, ?_, (laws m _).2 g (nonneg g hg) (by simp only [mul_assoc]; exact mem)⟩
      rw [E.map_map (fun k => (Φ k ^ (j k + 1)).toAddMonoidHom) (by simp [pow_succ]) (M i c), ← e]
      exact E.map_map _ (by simp [acts_acts]) m
  obtain ⟨V, _, mem⟩ : ∃ V : AddSubgroup (E.El fun k => AdicReg B r k × RealReg r h k), E.IsDef V ∧ ∀ m z, E.pair m z ∈ V ↔
      ∃ m', E.map (fun k => acts k R (T.gal (φ k).sheet)) m' = m ∧ E.pair m' z ∈ E.group fun k => Y k (s.point k * φ k) :=
    ⟨(E.group fun k => Y k (s.point k * φ k)).map (E.map fun k => (acts k R (T.gal (φ k).sheet)).prodMap (.id _)), inferInstance,
      fun m z => by
        simp only [AddSubgroup.mem_map, E.exists_pair, E.prodMap_map, E.fst_pair, E.snd_pair, E.id_map, E.pair_inj]
        exact ⟨fun ⟨m', _, h, e, e'⟩ => ⟨m', e, e' ▸ h⟩, fun ⟨m', e, h⟩ => ⟨m', z, h, e, rfl⟩⟩⟩
  obtain ⟨proj, _, small, eq⟩ : ∃ p : E.El (RealReg r h) →+ E.El (RealReg r h), E.IsDefHom p ∧
    E.dim p.range ≤ len E (r * X.rank * (2 * h)) ∧ ∀ z, p z = act X z := ⟨act X, (rank X).1, (rank X).2, fun _ => rfl⟩
  let inst (k : ℕ) : Module B.Adic[X] (C k) := .compHom _ (Polynomial.aeval (R := B.Adic) (Φ k)).toRingHom
  have poly (p : ℕ → B.Adic[X]) (c : E.El C) : p • c = E.map (fun k => (Polynomial.aeval (Φ k) (p k)).toAddMonoidHom) c := rfl
  obtain ⟨L, hL, le, moved, dim⟩ := (Z.system far E).exists_moved (M := C) (n := n) (j := j) fits fits' good ne
    (Scale.Bounded.small_log ⟨ε, Scale.Small.mono rate.succ fun k => by simpa using le_abs_self (j k + 1 - ε * k)⟩ fun _ => by positivity)
    (fun c => by
      simp only [poly, map_pow, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
      exact M_last c)
    (periodMap per E) (injective_periodMap per E)
    (fun b c => by simp only [poly, Polynomial.aeval_C]; exact periodMap_smul per E b c)
    (by simpa only [poly, Polynomial.aeval_X] using stable) V proj.range
    (fun c box => by
      obtain ⟨z, hz, -⟩ := moves _ some.some_mem c box
      refine ⟨z, ⟨z, ?_⟩, by simp only [poly, map_pow, Polynomial.aeval_X, mem]; exact hz⟩
      have : act (1 - X) z = 0 := by
        refine Submodule.span_induction (p := fun X _ => act X z = 0) ?_ (by rw [map_zero]; rfl) (fun _ _ _ _ a b => ?_)
          (fun A _ _ b => ?_) span
        · rintro _ ⟨g, hg, rfl⟩; exact zero (M_last c ▸ (key hg box hz _).2)
        · rw [map_add]; exact (congrArg₂ (· + ·) a b).trans (add_zero 0)
        · rw [smul_eq_mul, map_mul]; exact (congrArg (act A) b).trans (map_zero _)
      rw [map_sub, map_one] at this
      exact (eq z).trans (sub_eq_zero.1 this).symm)
    fun m h => by
      obtain ⟨m, rfl, box⟩ := (mem _ _).1 h
      exact (Z.mem_box far E).2 (fine.kernel E deg box)
  exact ⟨L, hL, le, moved, by linarith⟩

theorem ae_le_finrank [IsAlgClosed Ω] (hq : q.Prime) (conductor : T.LogConductor) (digits : Z.HasRealDigits ι U)
    (unitary : ∀ k, U k ∈ Matrix.unitaryGroup (Fin r) ℂ) (period : HasPeriod T q R Φ)
    (nil : ∀ k, (Φ k - algebraMap _ B.Adic a • 1) ^ (n + 1) = 0) {ν : ℕ}
    (big : ∀ k : ℕ, ν * B.unit * k ≤ log (Nat.card (C k))) {ω : ℂ} (value : B.emb a ι = exp (w / 2 * log q) * ω) (one_le : 1 ≤ ‖ω‖) :
    ∀ᵐ v, T.prime v = q → ∀ W : Submodule ℂ (Fin r → ℂ),
      (∀ x, (∀ g ∈ localSet (T.kernel v), g.u = log q → U g.sheet *ᵥ x = ω • x) → x ∈ W) → ν ≤ r * Module.finrank ℂ W := by
  obtain ⟨N, P₀, mild, generic, period⟩ := period
  obtain ⟨h, h0, thin⟩ := exists_pos_mul_lt (log_pos (Nat.one_lt_cast.2 hq.one_lt)) ((T.rank : ℝ) ^ 2)
  have large : exp (growth q B w ι) ≤ ι a := by
    rw [← B.norm_emb_apply, value, norm_mul, Complex.norm_of_nonneg (exp_pos _).le]
    exact le_mul_of_one_le_right (exp_pos _).le one_le
  have ne : a ≠ 0 := by rintro rfl; exact (exp_pos _).not_ge (by simpa using large)
  obtain ⟨σ⟩ := shrinking_of_le (a := a) (ι := ι) (Δ := growth q B w - Pi.single ι h) h0 (by simpa using large)
  obtain ⟨ε, 𝒟, ladder, lt, margin⟩ := σ.exists_isLadder (r ^ 2) (4 * h + degree (growth q B w)) one_pos
  have ε0 := ladder.pos
  have εh := mul_pos ε0 h0
  have g0 := mul_nonneg ε0.le (degree_growth_nonneg (q := q) (B := B) (w := w))
  have rate (S : Scale ℕ) := hasRate_ceil (S := S) ε0.le
  have deep : ∀ᶠ k : ℕ in atTop, T.rank ^ 2 * log (precision (ε * h) k) ≤ ⌈ε * k⌉₊ * log q := by
    filter_upwards with k
    grw [log_precision_le, ← Nat.le_ceil, abs_of_pos εh, ← thin]; linarith
  choose! Y regular' fine using fun D mem => digits (D := D) εh ε0 rate (by linarith [(margin D mem).1])
    (by simp only [map_add, map_smul, smul_eq_mul]; linarith [(margin D mem).2])
  let P (s : Situation T.toSites q) := P₀ s ∧ (∀ k, Z.start k ≤ s.u k) ∧
    ∀ D ∈ 𝒟, (∀ far (E : s.Model G), (Z.system far E).Good D) ∧ Z.IsFineBox s (fun k => ⌈ε * k⌉₊) ε D ι U (Y D)
  filter_upwards [T.ae_exists_isCentre hq, T.ae_frequently_stable (P := P) hq (mild.inf Z.mild)
    (generic.and <| (T.generic_le q Z.start).and <| ladder.finite.eventually_all.2 fun D h =>
      (Z.eventually_good (ladder.fits D h)).and (fine D h)) (.of_forall fun _ => trivial)] with v centre stable hv W hW
  obtain ⟨𝔔, centre⟩ := centre hv
  obtain ⟨y, regular, period⟩ := period 𝔔 centre.isMaximal centre.mem
  replace regular := regular.mono (N' := fun k => N k ⊓ Z.level k) (fun _ => inf_le_left) fun _ => le_rfl
  choose φ mem deg using fun k : ℕ => centre.isPrimeKernel.exists_mem ⌈ε * k⌉₊
  obtain ⟨X, t, sub, finite, some, rank, span⟩ := exists_projection (W := W) (H := {g ∈ localSet (T.kernel v) | g.u = log q})
    (fun g => (exp (w / 2 * g.u) : ℂ) • U g.sheet - B.emb a ι • 1) (fun g => by
      have : Commute (U g.sheet)ᴴ (U g.sheet) := (unitary _).1.trans (unitary _).2.symm
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
      exact Commute.sub_left (.smul_left (.sub_right (this.smul_right _) (.smul_right (.one_right _) _)) _) (.smul_left (.one_left _) _))
    ((centre.isPrimeKernel.exists_mem 1).imp fun _ h => by simpa using h) n fun x zero => hW x fun g mem one => by
      have := zero g ⟨mem, one⟩
      simp only [one, value, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, mul_smul, sub_eq_zero] at this
      exact smul_right_injective _ (by simp) this
  obtain ⟨s, -, hs, moves⟩ := ((stable hv).and_eventually <| (T.stable_self ..).and <| ladder.finite.eventually_all.2 fun D hD =>
    (Z.stable_moves (P := P) centre (.inr conductor) regular (fun _ => inf_le_right) (fun s h => period s h.1) (fun s h => h.2.1)
      (fun _ => hasRate_const 1) one_pos (ladder.fits D hD) (by simpa using ladder.fits D hD)).and <|
    finite.eventually_all.2 fun g hg => Z.stable_coordinates (P := P) centre conductor unitary regular (regular' D hD) (fun _ => inf_le_right)
      (fun s h => period s h.1) (fun s h => h.2.1) (fun s h => (h.2.2 D hD).2) (ladder.fits D hD)
      (eventually_le_of_hasRate (fun S => (rate S).succ) lt) deep mem deg (sub hg).1 (sub hg).2).exists
  obtain ⟨E, pos⟩ := exists_model_pos s
  have shape (D : Radii B) : D + ε • (growth q B w - Pi.single ι h) = D + ε • growth q B w - Pi.single ι (ε * h) := by
    rw [smul_sub, add_sub, ← Pi.single_smul', smul_eq_mul]
  have count := (le_dim_range (period s hs.1) E big).trans_lt <| (Z.system hs.2.1 E).dim_lt_of_ladder pos _ ladder (rate _)
    (b := r * X.rank) (by positivity) (smul_mem_range _ E) (fun D hD => (hs.2.2 D hD).1 _ E) fun D hD => by
      rw [shape, degree_single, mul_left_comm ε]
      exact Z.exists_moved (period s hs.1) (hs.2.2 D hD).2 hs.2.1 E (ladder.fits D hD) (shape D ▸ ladder.fits_add D hD)
        ((hs.2.2 D hD).1 _ E) ne (rate _) deg nil (by simpa only [pow_one, zero_smul, add_zero] using (moves D hD).1 hs E) some
        (fun g hg => by rw [(sub hg).2]; positivity) span fun g hg => (moves D hD).2 g hg hs E
  refine le_trans (not_lt.1 fun (lt : r * X.rank < ν) => count.not_ge (len_mono E ?_)) (Nat.mul_le_mul_left r rank)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lt) B.unit_pos.le

end FarBoxes

end FontaineMazurTheory.Local.Transport

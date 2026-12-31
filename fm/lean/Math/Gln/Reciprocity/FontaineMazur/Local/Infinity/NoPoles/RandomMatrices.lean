import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.RestrictionSmallMatrix
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.RealDigits
import Gln.Reciprocity.FontaineMazur.Local.Infinity.NoPoles.BarycentreOrbits

noncomputable section

open Real NumberField Filter MeasureTheory CatZeroCone EuclideanCone FontaineMazurTheory.Fine FontaineMazurTheory.Boxes FontaineMazurTheory.Traces FontaineMazurTheory.Local.Lattice
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.Local.Infinity.NoPoles

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω] {Λ : DepthSpace}
  {G : Ground Λ} [Registers G] {T : Tower K Ω G} {B : Base} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {V : Rep T B ι} {σ : InfinitePlace B.E} {bad : Finset ℕ}

open Scale Principle

section

variable {W Z U : Type} [Fintype W] [Finite Z] [Nonempty Z] [Finite U] [Nonempty U] {n : ℕ} {k x : K}

theorem norm_mul_entry_le {a b : Matrix ι ι ℂ} {p q : ℝ} (ha : ∀ j l, ‖a j l‖ ≤ p) (hb : ∀ j l, ‖b j l‖ ≤ q) (j l) :
    ‖(a * b) j l‖ ≤ Fintype.card ι * (p * q) :=
  (norm_sum_le_of_le _ fun m _ => norm_mul_le_of_le (ha j m) (hb m l)).trans (by simp)

theorem graph_comp (C : Probe T.toSites W) (a : Z → Matrix ι ι ℂ) (e : U ≃ Z) :
    graph V σ n C (fun u => a (e u)) = G.points.relabel (.prodCongr (.refl _) e.symm) (graph V σ n C a) :=
  (relabel_upper _ _ (by simp)).symm

theorem graph_fst (C : Probe T.toSites W) (a : Z → Matrix ι ι ℂ) :
    graph V σ n C (fun z : Z × U => a z.1) = G.points.relabel (.prodAssoc ..) (G.points.sum (graph V σ n C a) 0) := by
  unfold graph; rw [← upper_fst]; exact (relabel_upper _ _ fun _ _ _ => Iff.rfl).symm

variable (V) in
def turned (h : ℕ) (x : K) (r : Matrix ι ι (RealDigits (2 ^ h))) : Matrix ι ι ℂ := cube ι h r * V.real x⁻¹

@[simp] theorem turned_one (h : ℕ) : turned V h 1 = cube ι h := funext fun _ => by simp [turned, V.real_one]

variable (V) in
def shift (h : ℕ) (b : U → Matrix ι ι ℂ) (k : K) : Equiv.Perm (Matrix ι ι (RealDigits (2 ^ h)) × U) :=
  slide fun u => (b u * V.real k).map fun z => realDigits _ (z / 2 ^ h)

variable (V σ n) in
def shifted (h : ℕ) (C : Probe T.toSites W) (b : U → Matrix ι ι ℂ) (k x : K) :=
  graph V σ n C fun z => turned V h x (shift V h b k z).1

theorem shifted_eq (h : ℕ) (C : Probe T.toSites W) (b : U → Matrix ι ι ℂ) (k x : K) : shifted V σ n h C b k x =
    G.points.relabel (.prodCongr (.refl _) (shift V h b k).symm) (G.points.relabel (.prodAssoc ..) (G.points.sum (graph V σ n C (turned V h x)) 0)) := by
  rw [← graph_fst, ← graph_comp, shifted]

variable (V σ n U) in
def marking (h : ℕ) (g : K) (z : Matrix ι ι (Res B n) × Matrix ι ι (RealDigits (2 ^ h)) × U) : Res B n :=
  traceForm V n g z.1 - reading V σ n g (cube ι h z.2.1)

theorem relabel_marking (h : ℕ) {C : Probe T.toSites W} (mem : ∀ w, T.gal (C.rep w).sheet ∈ V.sub) (b : U → Matrix ι ι ℂ)
    (hk : T.gal k ∈ V.sub) (hx : T.gal x ∈ V.sub) (same : reduced V n x⁻¹ = reduced V n k⁻¹) :
    G.points.relabel (.prodCongr (reducedUnit n hk)⁻¹.mulRight (shift V h b k).symm)
      (upper G C.apart (Fintype.card (ι × ι)) fun w => marking V σ U n h (x⁻¹ * (C.rep w).sheet)) = shifted V σ n h C b k x := by
  have inv : T.gal x⁻¹ ∈ V.sub := by simpa
  refine relabel_upper _ _ fun w y z => ?_
  simp [-Matrix.coe_units_inv, marking, traceForm_apply, reading, turned, reduced_mul inv (mem w), V.real_mul inv (mem w), same, Matrix.mul_assoc,
    Matrix.trace_mul_comm (reduced V n k⁻¹), Matrix.trace_mul_comm (V.real x⁻¹)]

variable (V) in
def IsFixed (v : T.Place) (a : ℝ) (b : U → Matrix ι ι ℂ) : Prop :=
  ∀ φ ∈ localGroup (V.sub.comap T.gal) v, T.gal φ.sheet = 1 ∧ ∀ u j l, ‖(b u * V.real φ.sheet - b u) j l‖ ≤ a

end

variable (V) in
theorem exists_orbit_bound (a : ℝ) : ∃ a', ∀ {U : Type} {b : U → Matrix ι ι ℂ} {c n h : ℕ} {v k x}, 0 < c → n ≤ h → T.gal k ∈ V.sub →
    (∀ u j l, ‖b u j l‖ ≤ a * 2 ^ h) → IsFixed V v a b → OnOrbit V (fineGauge V c h) v k x →
    T.gal x ∈ V.sub ∧ reduced V n x⁻¹ = reduced V n k⁻¹ ∧ ∀ u j l, ‖(b u * V.real k * V.real x⁻¹ - b u) j l‖ ≤ a' := by
  obtain ⟨L, lip⟩ := V.lipschitz
  refine ⟨Fintype.card ι * (Fintype.card ι * (a * |L|) * 1) + a, fun {U b c n h v k x} pos le hk size fixed ⟨φ, mem, near⟩ => ?_⟩
  obtain ⟨one, fix⟩ := fixed _ (inv_mem mem)
  change T.gal φ.sheet⁻¹ = 1 at one
  have hφ : T.gal φ.sheet⁻¹ ∈ V.sub := one ▸ one_mem _
  obtain ⟨ε, e⟩ : ∃ ε, k * x⁻¹ = ε * φ.sheet⁻¹ := ⟨k * x⁻¹ * φ.sheet, by simp⟩
  have : (fineGauge V c h).len ⟨0, ε⟩ < 1 := by
    rwa [← Gauge.len_inv, show (⟨0, (φ.sheet * k)⁻¹ * x⟩ : Pt K)⁻¹ = ⟨0, x⁻¹ * φ.sheet⟩ * ⟨0, k⟩ by ext <;> simp [mul_assoc],
      Gauge.len_comm, show (⟨0, k⟩ * ⟨0, x⁻¹ * φ.sheet⟩ : Pt K) = ⟨0, ε⟩ by ext <;> simp [← mul_assoc, e]] at near
  obtain ⟨level, -, lie⟩ := of_len_lt this
  replace level : T.gal ε ∈ V.level n := V.antitone (by nlinarith) level
  have level' : T.gal (k * x⁻¹) ∈ V.level n := by rwa [e, map_mul, one, mul_one]
  have hx : T.gal x⁻¹ ∈ V.sub := (V.sub.mul_mem_cancel_left hk).1 (map_mul T.gal .. ▸ (V.of_mem level').1)
  refine ⟨by simpa using hx, ?_, fun u j l => ?_⟩
  · rw [← inv_mul_cancel_left k x⁻¹, reduced_mul (by simpa) (V.of_mem level').1, show reduced V n (k * x⁻¹) = 1 from V.map_eq_one level', mul_one]
  have small j l : ‖(V.real ε - 1) j l‖ ≤ |L| / 2 ^ h := by
    have := T.lieDist_nonneg ε 1
    rw [le_div_iff₀ (by positivity)]
    calc _ ≤ |L| * T.lieDist ε 1 * 2 ^ h := by gcongr; exact (lip ε j l).trans (by gcongr; exact le_abs_self L)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_of_le_one_right (abs_nonneg L) (by simpa [mul_comm] using lie)
  rw [Matrix.mul_assoc, ← V.real_mul hk hx, e, V.real_mul (V.of_mem level).1 hφ,
    show b u * (V.real ε * V.real φ.sheet⁻¹) - b u = b u * (V.real ε - 1) * V.real φ.sheet⁻¹ + (b u * V.real φ.sheet⁻¹ - b u) by noncomm_ring]
  exact norm_add_le_of_le (norm_mul_entry_le (fun j l => (norm_mul_entry_le (size u) small j l).trans_eq (by field_simp)) (V.norm_le hφ) j l) (fix u j l)

variable {I : Type} {S : Scale I} {Z U W : I → Type} {n h : I → ℕ} {k x : I → K} {a a' : ∀ i, Z i → Matrix ι ι ℂ} {b : ∀ i, U i → Matrix ι ι ℂ}

variable (σ) in
theorem hasSmallRange_nearest_sub_sub {f g g' : ∀ i, Z i → ℂ} {c} (mild : Mild S c) (le : ∀ i z, ‖f i z - g i z - g' i z‖ ≤ c i) :
    S.HasSmallRange fun i z => nearest B σ (f i z) - nearest B σ (g i z) - nearest B σ (g' i z) := by
  have s (f : ∀ i, Z i → ℂ) := sized_sub_floor (B := B) (S := S) fun i z => Pi.single σ (f i z)
  have t : Sized (B := B) S 0 fun i z => Pi.single σ (f i z - g i z - g' i z) :=
    ⟨c, mild, fun i z w => (norm_le_pi_norm _ w).trans (by simpa [Pi.norm_single] using le i z)⟩
  refine Sized.few (r := 0) ((t.sub (((s f).sub (s g)).sub (s g'))).of_eq fun i z => ?_) (small_of_nonpos (by simp))
  simp only [nearest, map_sub, Pi.single_sub]; abel

theorem isAlmostHom_traceReading : S.IsAlmostHom fun i => reading V σ (n i) (k i) :=
  have near : S.IsAlmostHom fun _ => nearest B σ :=
    ⟨⟨(hasSmallRange_nearest_sub_sub σ (mild_const 0) (f := fun _ (z : ℂ × ℂ) => z.1 + z.2) (g := fun _ z => z.1) (g' := fun _ z => z.2) (by simp)).of_eq fun _ _ => sub_sub ..⟩⟩
  (isAlmostHom_of_add (θ := fun i => residue B (n i)) (by simp)).comp
    (near.comp (isAlmostHom_of_add (θ := fun i a => (V.real (k i) * a).trace) (by simp [mul_add])))

variable (S) in
def Tiny (a : ∀ i, Z i → Matrix ι ι ℂ) : Prop := ∀ j l, Null S (fun _ => 1) fun i z => a i z j l

theorem Tiny.of_eq (t : Tiny S a) (e : ∀ i z, a i z = a' i z) : Tiny S a' := fun j l => (t j l).of_eq (by simp [e])

theorem Tiny.add (t : Tiny S a) (t' : Tiny S a') : Tiny S fun i z => a i z + a' i z := fun j l => (t j l).add (t' j l)

theorem tiny_of_le {c : ℝ} (le : ∀ i z j l, ‖a i z j l‖ ≤ c) : Tiny S a := fun j l => (mild_const c).null (by simp [le])

theorem Tiny.mul_real (t : Tiny S a) (mem : ∀ i, T.gal (k i) ∈ V.sub) : Tiny S fun i z => a i z * V.real (k i) := fun j l =>
  (null_sum .univ fun m => (t j m).mul ((mild_const 1).mono fun i => V.norm_le (mem i) m l)).of_eq (by simp [Matrix.mul_apply, mul_comm])

theorem Tiny.comap {J : Type} (t : Tiny S a) (p : J → I) : Tiny (S.comap p) fun j => a (p j) := fun j l =>
  have ⟨_, _, few, mild, le⟩ := t j l
  ⟨_, _, few.comap p, mild.pull (·.comap p), fun _ => le _⟩

theorem Tiny.close (t : Tiny S fun i z => a i z - a' i z) (mem : ∀ i, T.gal (k i) ∈ V.sub) :
    S.Close (fun i z => reading V σ (n i) (k i) (a i z)) fun i z => reading V σ (n i) (k i) (a' i z) := by
  obtain ⟨g, c, few, mild, le⟩ := (null_sum .univ fun j => t.mul_real mem j j).of_eq
    (g := fun i z => (V.real (k i) * a i z).trace - (V.real (k i) * a' i z).trace) fun i z => by
      rw [← Matrix.trace_sub, ← mul_sub, Matrix.trace_mul_comm]; rfl
  simp only [Nat.cast_one, one_mul] at le
  exact ⟨(((hasSmallRange_nearest_sub_sub σ mild le).add (few.map fun _ => nearest B σ)).map fun i => residue B (n i)).of_eq (by simp [reading])⟩

variable (h b) in
def InCube : Prop := ∃ c : ℝ, ∀ i u j l, ‖b i u j l‖ ≤ c * 2 ^ h i

theorem InCube.mul_real : InCube h b → (∀ i, T.gal (k i) ∈ V.sub) → InCube h fun i u => b i u * V.real (k i)
  | ⟨c, le⟩, mem => ⟨Fintype.card ι * c, fun i u j l => (norm_mul_entry_le (le i u) (V.norm_le (mem i)) j l).trans_eq (by ring)⟩

theorem inCube_turned (mem : ∀ i, T.gal (x i) ∈ V.sub) : InCube h fun i => turned V (h i) (x i) :=
  InCube.mul_real ⟨2, fun i r j l => by simpa [cube, mul_comm (2 : ℝ)] using norm_realLift_le (r j l)⟩ (by simpa)

theorem InCube.tiny (size : InCube h b) (mem : ∀ i, T.gal (k i) ∈ V.sub) :
    Tiny S fun i z => cube ι (h i) (shift V (h i) (b i) (k i) z).1 - (cube ι (h i) z.1 + b i z.2 * V.real (k i)) := fun j l => by
  obtain ⟨c, le⟩ := size.mul_real mem
  let f i (z : Matrix ι ι (RealDigits (2 ^ h i)) × U i) := (b i z.2 * V.real (k i)) j l / 2 ^ h i
  obtain ⟨g, e, few, mild, near⟩ := (null_realLift_add (S := S) (M := fun i => 2 ^ h i) (fun i z => z.1 j l) fun i z => realDigits _ (f i z)).add
    ((mild_const c).null_realLift (f := f) fun i z => by simpa [f, div_le_iff₀] using le i z.2 j l)
  refine ⟨_, e, few.map fun i z => 2 ^ h i * z, mild, fun i z => le_of_eq_of_le ?_ (near i z)⟩
  rw [Nat.cast_one, one_mul, ← Complex.norm_natCast, ← norm_mul]
  congr 1
  simp [cube, shift, f]; field_simp; ring

variable [∀ i, Finite (Z i)] [∀ i, Nonempty (Z i)] [∀ i, Finite (U i)] [∀ i, Nonempty (U i)] [∀ i, Fintype (W i)]
  {C : ∀ i, Probe T.toSites (W i)} {β : I → G.points.Pairing} {c₁ : ℝ}

theorem short_shifted (mem : ∀ i w, T.gal ((C i).rep w).sheet ∈ V.sub) (size : InCube h b) (hk : ∀ i, T.gal (k i) ∈ V.sub) (hx : ∀ i, T.gal (x i) ∈ V.sub)
    (near : ∀ i u j l, ‖(b i u * V.real (k i) * V.real (x i)⁻¹ - b i u) j l‖ ≤ c₁) :
    S.Short fun i => dist (shifted V σ (n i) (h i) (C i) (b i) (k i) (x i)) (graph V σ (n i) (C i) fun z => turned V (h i) (x i) z.1 + b i z.2) := by
  have t : Tiny S fun i z => turned V (h i) (x i) (shift V (h i) (b i) (k i) z).1 - (turned V (h i) (x i) z.1 + b i z.2) :=
    (((size.tiny hk).mul_real (V := V) (k := fun i => (x i)⁻¹) (by simpa)).add (tiny_of_le fun i z => near i z.2)).of_eq fun i z => by
      simp only [turned]; noncomm_ring
  exact short_equations G _ (fun i => (C i).apart) (fun i w => traceForm_surjective (mem i w))
    (f := fun i w z => reading V σ (n i) ((C i).rep w).sheet (turned V (h i) (x i) (shift V (h i) (b i) (k i) z).1))
    (f' := fun i w z => reading V σ (n i) ((C i).rep w).sheet (turned V (h i) (x i) z.1 + b i z.2))
    ((t.comap Sigma.fst).close fun j : Σ i, W i => mem j.1 j.2)

theorem cancel_real (hx : ∀ i, T.gal (x i) ∈ V.sub) (i u j l) : ‖(b i u * V.real (x i) * V.real (x i)⁻¹ - b i u) j l‖ ≤ 0 := by
  rw [Matrix.mul_assoc, ← V.real_mul (hx i) (by simpa using hx i)]; simp [V.real_one]

variable [S.Moderate fun i => Res B (n i)]

instance moderate_adic : S.Moderate fun i => Matrix ι ι (Res B (n i)) := inferInstanceAs (S.Moderate fun i => ι → ι → Res B (n i))

theorem small_slack_add (mem : ∀ i w, T.gal ((C i).rep w).sheet ∈ V.sub) (size : InCube h b) (hx : ∀ i, T.gal (x i) ∈ V.sub)
    (good : S.Small fun i => slack (β i) (graph V σ (n i) (C i) (cube ι (h i)))) :
    S.Small fun i => slack (β i) (graph V σ (n i) (C i) fun z : _ × _ => turned V (h i) (x i) z.1 + b i z.2) := by
  have one (_ : I) : T.gal 1 ∈ V.sub := by simp
  have h₁ := small_slack_of_short (β := β) (short_symm (short_shifted (σ := σ) (n := n) mem (inCube_turned (h := h) hx) one one (cancel_real one)))
    (good.mono fun i => by rw [shifted_eq, slack_relabel, slack_sum_zero, turned_one])
  have h₂ := small_slack_of_short (β := β) (short_shifted (σ := σ) (n := n) mem (inCube_turned (h := h) one) hx hx (cancel_real hx))
    (h₁.mono fun i => by
      rw [← slack_relabel _ (Equiv.prodComm _ _).symm, ← graph_comp]
      exact (congrArg (fun a => slack (β i) (graph V σ (n i) (C i) a)) (funext fun _ => add_comm ..)).le)
  exact small_slack_of_short (short_symm (short_shifted mem size hx hx (cancel_real hx)))
    (h₂.mono fun i => by rw [shifted_eq, shifted_eq, slack_relabel, slack_relabel, slack_sum_zero, slack_sum_zero])

variable [S.Moderate U] [∀ i, (β i).IsLocal] {u l e : I → ℝ}

theorem degenerates_shifted {g : I → Gauge K} (probe : ∀ i, IsSpanningTraceSystem V bad (n i) (g i) (u i) (l i) (e i) (C i)) (size : InCube h b)
    (hk : ∀ i, T.gal (k i) ∈ V.sub) (hx : ∀ i, T.gal (x i) ∈ V.sub) (near : ∀ i u j l, ‖(b i u * V.real (k i) * V.real (x i)⁻¹ - b i u) j l‖ ≤ c₁)
    (good : S.Small fun i => slack (β i) (graph V σ (n i) (C i) (cube ι (h i)))) :
    Degenerates (Fintype.card (ι × ι)) S β (fun i => G.points.relabel outer (shifted V σ (n i) (h i) (C i) (b i) (k i) (x i)))
      fun i => graph V σ (n i) (C i) (b i) := by
  have mem i := (probe i).mem
  have split := short_equations G (Fintype.card (ι × ι)) (S := S) (fun i => (C i).apart) (fun i => (probe i).areForms.onto)
    (f := fun i w (z : _ × _) => reading V σ (n i) ((C i).rep w).sheet (turned V (h i) (x i) z.1 + b i z.2))
    (f' := fun i w z => reading V σ (n i) ((C i).rep w).sheet (turned V (h i) (x i) z.1) + reading V σ (n i) ((C i).rep w).sheet (b i z.2))
    (isAlmostHom_traceReading.map_add _ _)
  exact (degenerates (fun i => (C i).apart) (fun i => (probe i).areForms) (fun i w r => reading V σ (n i) ((C i).rep w).sheet (turned V (h i) (x i) r))
    (fun i w u => reading V σ (n i) ((C i).rep w).sheet (b i u)) (small_slack_of_short (short_symm split) (small_slack_add mem size hx good))).near <|
      (short_trans (short_shifted mem size hk hx near) split).mono (fun _ => dist_nonneg) fun _ => (G.points.dist_relabel ..).le

variable (V bad) in
def Descends {A α : Type} [Finite A] [Nonempty A] (c n h : ℕ) (u l e a : ℝ) (κ : K → A → α) (β : G.points.Pairing) (v : T.Place) (k : K) : Prop :=
  ∀ t : G.points.Point A, ∃ (W : Type) (_ : Fintype W) (C C' : Probe T.toSites W) (x x' : K),
    OnOrbit V (fineGauge V c h) v k x ∧ OnOrbit V (fineGauge V c h) v k x' ∧
    IsSpanningTraceSystem V bad n (fineGauge V c h) u u e C ∧ IsSpanningTraceSystem V bad n (fineGauge V c h) u l e C' ∧
    ⟪t, upper G C'.apart (Fintype.card (ι × ι)) fun w => κ (x'⁻¹ * (C'.rep w).sheet)⟫ ≤
      β.pair t (upper G C.apart (Fintype.card (ι × ι)) fun w => κ (x⁻¹ * (C.rep w).sheet)) + a * ‖t‖

theorem IsTight.small_slack {c : ℕ} (tight : IsTight V σ bad c) (pos : 0 < c) (le : ∀ i, n i ≤ h i) (sh : S.Small fun i => log (h i + 2))
    (se : S.Small e) {e' : I → ℝ} (le' : ∀ i, e' i ≤ e i) (high : ∀ i, IsSpanningTraceSystem V bad (n i) (fineGauge V c (h i)) (u i) (l i) (e i) (C i))
    {W₀ : I → Type} [∀ i, Fintype (W₀ i)] {C₀ : ∀ i, Probe T.toSites (W₀ i)} (low : ∀ i, IsSpanningTraceSystem V bad (n i) (fineGauge V c (h i)) (u i) (u i) (e i) (C₀ i))
    (good : S.Small fun i => slack (β i) (graph V σ (n i) (C₀ i) (cube ι (h i)))) (size : ∀ i u j l, ‖b i u j l‖ ≤ c₁ * 2 ^ h i) {v : I → T.Place}
    (fixed : ∀ i, IsFixed V (v i) c₁ (b i)) (hk : ∀ i, T.gal (k i) ∈ V.sub) {a : ℝ}
    (descends : ∀ i, Descends V bad c (n i) (h i) (u i) (l i) (e' i) a (marking V σ (U i) (n i) (h i)) (β i) (v i) (k i)) :
    S.Small fun i => slack (β i) (graph V σ (n i) (C i) (b i)) := by
  let w i := (Equiv.prodCongr (reducedUnit (n i) (hk i))⁻¹.mulRight (shift V (h i) (b i) (k i)).symm).trans outer
  choose W' _ D D' x x' on on' target source principle using fun i =>
    descends i (G.points.relabel (w i).symm (testOf (Fintype.card (ι × ι)) _ (graph V σ (n i) (C i) (b i))))
  replace target i := (target i).mono (le' i)
  replace source i := (source i).mono (le' i)
  obtain ⟨a', orbit⟩ := exists_orbit_bound V c₁
  choose hx same near using fun i => orbit pos (le i) (hk i) (size i) (fixed i) (on i)
  choose hx' same' near' using fun i => orbit pos (le i) (hk i) (size i) (fixed i) (on' i)
  obtain ⟨short, deep⟩ := tight le sh se source high
  have generic := (deep (fun i => ∑ w, (D' i).depth w) (se.mono fun i => by
    rw [size_sum]; exact (abs_sub_le_iff.1 (source i).total).2)).mono fun _ => slack_generic_le ..
  have one (_ : I) : T.gal 1 ∈ V.sub := by simp
  have d₁ := degenerates_shifted source ⟨_, size⟩ hk hx' near' generic
  have d₂ := degenerates_shifted source ⟨_, size⟩ one one (cancel_real one) generic
  have d₃ := (degenerates_shifted high ⟨_, size⟩ one one (cancel_real one) (small_slack_of_short (short_symm short) generic)).near
    (y' := fun i => G.points.relabel outer (shifted V σ (n i) (h i) (D' i) (b i) 1 1)) <| short.mono (fun _ => dist_nonneg) fun i => by
      rw [shifted_eq, shifted_eq, Points.dist_relabel, Points.dist_relabel, Points.dist_relabel, Points.dist_sum_left, turned_one]
  have bound : S.Bounded fun i => ‖graph V σ (n i) (C i) (b i)‖ ^ 2 := (Moderate.bounded.const_mul _).mono fun _ => norm_upper_sq_le ..
  refine (degenerates_shifted target ⟨_, size⟩ hk hx near (small_slack_of_short (tight le sh se target low).1 good)).small_slack
    (short_trans (short_trans d₁.short (short_symm d₂.short)) d₃.short)
    (((Moderate.bounded (A := fun i => Res B (n i))).const_mul (Fintype.card (ι × ι) ^ 2)).mono fun _ => by rw [Points.norm_relabel]; exact norm_upper_sq_le ..)
    bound (fun i => ((high i).areForms.mass_eq _ fun _ u => reading V σ _ _ (b i u)).trans ((target i).areForms.mass_eq _ fun _ u => reading V σ _ _ (b i u)).symm)
    (small_norm_equations _ (fun i _ u => reading V σ _ _ (b i u)) (fun i => (target i).areForms) (se.mono fun i => (target i).spans)) d₃.slack ?_
  refine ((S.short_const a).mul (bounded_add_inward (s := Fintype.card (ι × ι))
    (y := fun i => G.points.sum (0 : G.points.Point (Matrix ι ι (RealDigits (2 ^ h i)))) (graph V σ (n i) (C i) (b i)))
    (bound.mono fun _ => by rw [Points.norm_zero_sum]))).mono fun i => ?_
  have := principle i
  rw [← G.points.inner_relabel (w i), ← (β i).pair_relabel (w i), Points.relabel_relabel_symm, Points.norm_relabel] at this
  rw [← relabel_marking _ (source i).mem _ (hk i) (hx' i) (same' i), ← relabel_marking _ (target i).mem _ (hk i) (hx i) (same i),
    G.points.relabel_relabel, G.points.relabel_relabel]
  exact sub_le_iff_le_add'.2 this

end FontaineMazurTheory.Local.Infinity.NoPoles

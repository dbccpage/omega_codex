import Gln.Reciprocity.FontaineMazur.Local.Transport.FarBoxes
import Gln.Reciprocity.FontaineMazur.Local.Transport.BoxesRealDigits
import Gln.Reciprocity.FontaineMazur.Local.Transport.FrobeniusBound
import Gln.Reciprocity.FontaineMazur.Local.Lattice.RealCoordinates

noncomputable section

open Real NumberField FontaineMazurTheory.Fine

namespace FontaineMazurTheory.Local.Lattice.Far

open Transport

variable {K : Type} [Group K] [TowerGroup K] {Ω : Type} [Field Ω] [CharZero Ω] [IsGalois ℚ Ω]
  {Λ : DepthSpace} {G : Ground Λ} [Registers G] {w r : ℕ} [NeZero r] {T : Tower K Ω G} {B : Boxes.Base}
  {R : Gal(Ω/ℚ) →* Matrix (Fin r) (Fin r) B.Adic} {V : Rep T B (Fin r)} {σ : InfinitePlace B.E} {real : Prop}
  (F : Far V σ real) (q : ℕ) (sub : V.sub = ⊤) (adic : V.adic = R) (hβ : V.β = w / 2) {h : ℝ} {ϱ : ℕ → InfinitePlace B.E → ℝ}

instance (s : Situation T.toSites q) : s.scale.Moderate (Lattice.Res B) := inferInstanceAs (s.scale.Moderate (Transport.Res B))

theorem eventually_misses (ok : ∀ k, Readable B real k (precision h k)) (shape : IsShape levels (fun k => k) (precision h) ϱ) (kind : Bool) :
    ∀ᶠ s in T.generic q, ∀ E : s.Model G, F.Misses s.point ok shape E kind := by
  refine T.generic_injOn _ (fun k u => F.point ok shape k (.central u)) (fun k => 3 * F.far k)
    (fun s far => F.isCrudeSubgroup _ ok shape (x := s.point) far) fun s far E => F.misses_of_deep ok shape (x := s.point) far E ?_ kind
  refine (s.comparable.add (s.scale.small_const (-log (MeasureTheory.volume.real {v | T.prime v = q})))).mono fun k => ?_
  rw [← s.whole_depth, s.whole.size_depth, log_mul (s.whole.δ_pos k).ne' (s.whole.isBand k).real_pos.ne']
  simp only [Situation.whole_δ, Situation.whole_band, Pt.central_u]; linarith

theorem real_eq_one {g : K} (h : T.rep g = 1) : V.real g = 1 := by
  obtain ⟨C, le⟩ := V.lipschitz
  ext j l
  simpa [(T.lieDist_eq_zero g 1).2 (by simpa using h), sub_eq_zero] using le g j l

theorem hasRealDigits (hreal : real) : (F.boxes q sub adic hβ).HasRealDigits σ V.real := by
  intro D h ε j h0 ε0 rate low high
  have g0 := mul_nonneg ε0.le (degree_growth_nonneg (q := q) (B := B) (w := w))
  have top : degree (D + ε • growth q B w) = degree D + ε * degree (growth q B w) := by simp
  have cut : degree (D + ε • growth q B w - Pi.single σ h) = degree (D + ε • growth q B w) - 2 * h := by simp
  have all (γ : Gal(Ω/ℚ)) : γ ∈ V.sub := by simp [sub]
  have prec (k : ℕ) : log (precision h k) ≤ h * k := by simpa only [abs_of_pos h0] using log_precision_le h k
  have ok (k : ℕ) : Readable B real k (precision h k) := .inr ⟨hreal, (prec k).trans (by rw [mul_comm]; gcongr; linarith)⟩
  have shapes (D : Radii B) (low : 2 * h ≤ degree D) (high : degree D ≤ B.unit) :
      IsShape levels (fun k => k) (precision h) fun k w => k * D w := by
    constructor <;> refine Scale.small_of_nonpos fun k => ?_ <;> rw [sum_mul_radii] <;> nlinarith [prec k, k.cast_nonneg (α := ℝ)]
  have near (S : Scale ℕ) (ι) : S.Small fun k => |k * D ι + V.β * (j k * log q) - k * (D + ε • growth q B w) ι| :=
    (Scale.Small.const_mul (rate S) |w / 2 * log q|).mono fun k => by
      rw [← abs_mul]; exact (congrArg abs (by simp [hβ, growth]; ring)).le
  have shape := shapes D (by linarith) (by linarith)
  have wide := (shapes _ (by linarith) high.le).of_near (near levels)
  have thin := shapes (D + ε • growth q B w - Pi.single σ h) (by linarith) (by linarith)
  have point {D : Radii B} (fits : Transport.Fits D) (shape : IsShape levels (fun k => k) (precision h) fun k w => k * D w) :
    (F.boxes q sub adic hβ).point D = F.coarse shape := dif_pos fits
  refine ⟨F.point ok shape, F.isRegularFamily ok shape, ?_⟩
  filter_upwards [T.generic_le q fun k => 3 * F.far k, F.eventually_misses q ok shape true, F.eventually_misses q ok wide true,
    F.eventually_misses q ok wide false, F.eventually_misses q ok thin true] with s far m₀ m₁ m₂ m₃
  have flat (E : s.Model G) {x : ℕ → Pt K} (le : ∀ k, s.u k ≤ (x k).u) (g : ℕ → K) {m z}
      (mem : E.pair m z ∈ E.group fun k => F.point ok shape k (x k * ⟨0, g k⟩)) :
      E.pair (E.map (fun k => acts k R (T.gal (g k))) m) (leftMap E (fun k => V.real (g k)) z) ∈ E.group fun k => F.point ok shape k (x k) := by
    have := F.flat_mem ok shape (g := fun k => ⟨0, g k⟩) (fun k => (far k).trans (le k)) E (fun _ => all _) (s.scale.small_const |0|)
      (fun k => by simpa using (far k).trans (le k)) mem
    simp only [mul_zero, exp_zero, Complex.ofReal_one, one_smul, adic] at this
    exact this
  have back (E : s.Model G) (g : ℕ → K) (z : E.El (RealReg r h)) : leftMap E (fun k => V.real (g k)⁻¹) (leftMap E (fun k => V.real (g k)) z) = z := by
    have mild (g : ℕ → K) : MildEntries s.scale fun k => V.real (g k) := fun _ _ => (mild_const 1).mono fun _ => V.norm_le (all _) ..
    simp only [leftMap_leftMap E z (mild _) (mild g), ← V.real_mul (all _) (all _), inv_mul_cancel, V.real_one, leftMap_one]
  have nested (E : s.Model G) {φ : ℕ → Pt K} (deg : ∀ k, (φ k).u = j k * log q) {m z}
      (mem : E.pair m z ∈ E.group fun k => F.point ok shape k (s.point k * φ k)) :
      E.pair (E.map (fun k => acts k R (T.gal (φ k).sheet)) m) (leftMap E (fun k => V.real (φ k).sheet) z) ∈
        E.group fun k => F.point ok wide k (s.point k) := by
    have e (k : ℕ) : s.point k * φ k = s.point k * .central (j k * log q) * ⟨0, (φ k).sheet⟩ := by ext <;> simp [deg]
    simp only [e] at mem
    exact F.nested ok shape (x := s.point) (q := fun k => j k * log q) E wide far (fun _ => by positivity)
      (fun _ => Scale.small_of_nonpos (by simp)) (fun _ _ => rfl) (flat E (fun k => by simp; positivity) _ mem)
  refine ⟨⟨fun x le => F.isCrudeSubgroup _ ok shape fun k => (far k).trans (le k), fun x le g one E m z => ?_⟩, fun E m mem => ?_,
    fun E φ z deg mem => ?_, fun E φ m deg mem => ?_, fun E => ⟨leftHom _ _ E, fun X => ?_, fun x le m z => ⟨fun a mem => ?_, fun g pos mem => ?_⟩⟩⟩
  · have same : leftMap E (fun k => V.real (g k)) z = z := by simp only [real_eq_one (one _), leftMap_one]
    refine ⟨fun mem => same ▸ flat E le g mem, fun mem => ?_⟩
    have e (k : ℕ) : x k * ⟨0, g k⟩ * ⟨0, (g k)⁻¹⟩ = x k := by ext <;> simp
    have := flat E (x := fun k => x k * ⟨0, g k⟩) (by simpa using le) (fun k => (g k)⁻¹) (by simpa only [e] using mem)
    rwa [E.map_map_eq_self (by simp [acts_acts]), ← same, back] at this
  · rw [point ⟨by linarith, by linarith⟩ shape] at mem
    exact F.exists_coordinates ok shape (x := s.point) far E (m₀ E) mem
  · have := nested E deg mem
    rw [map_zero] at this
    rw [← back E (fun k => (φ k).sheet) z, (m₁ E).graph this, map_zero]
  · have := nested E deg mem
    rw [map_zero] at this
    rw [point ⟨by linarith, by linarith⟩ thin]
    refine (F.mem_kernel_iff ok thin wide (x := s.point) far E (fun ι => ((near _ ι).add s.scale.small_one).mono fun k => ?_) (m₃ E) (m₂ E)).1 this
    obtain ⟨a, b⟩ := abs_le.1 (le_refl |k * D ι + V.β * (j k * log q) - k * (D + ε • growth q B w) ι|)
    rw [narrow, Pi.sub_apply, Pi.single_apply, abs_le]
    split_ifs <;> constructor <;> linarith [prec k, le_log_precision h k]
  · refine ⟨inferInstanceAs (E.IsDefHom (leftMap E fun _ => X)), (rank_leftMap_le E X).trans (E.value_mono fun k => ?_)⟩
    grw [prec, Fintype.card_fin]; linarith
  · have := F.scale_mem ok shape shape (a := fun _ => a) (fun k => (far k).trans (le k)) E
      ⟨_, mild_const ‖B.emb a‖, fun _ _ ι => by simpa using norm_le_pi_norm (B.emb a) ι⟩ mem
    simp only [sub_self, exp_zero, Complex.ofReal_one, one_mul] at this
    exact this
  · have := F.flat_mem ok shape (g := fun _ => g) (fun k => (far k).trans (le k)) E (fun _ => all _) (s.scale.small_const _)
      (fun k => le_add_of_le_of_nonneg ((far k).trans (le k)) pos) mem
    rw [adic, hβ] at this
    exact this

end FontaineMazurTheory.Local.Lattice.Far

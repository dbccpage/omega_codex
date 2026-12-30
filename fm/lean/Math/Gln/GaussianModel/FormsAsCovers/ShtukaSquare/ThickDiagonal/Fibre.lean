import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.FiniteRank
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.ThickDiagonal.Lemmas

noncomputable section
namespace FormsAsCovers.Blur.Diagonal
open Grand GaussianFoundations GaussianFoundations.Laurent Filter Topology Square
open QuaternionForms hiding red ulim
open scoped ENNReal

variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] {S : Square L n} {A : Set (Label n)} {θ t a t₀ : ℝ} {f σ : S.R} {D D' E : ℝ × ℝ}
  {𝔞 𝔟 : ℝ × ℝ → Set S.R} {F F' : Set S.R}

theorem Square.theta_comm (D) (f : S.R) : Commute (S.theta D) f := (Apart.of_fixed fun γ => by simp only [theta, smul_mul', ← map_smul, S.Θ_scalar]).comm

variable (S) in
def Square.multiples (𝔞 : ℝ × ℝ → Set S.R) (E : ℝ × ℝ) : AddSubgroup S.R := .closure {z | ∃ D, ∃ f ∈ 𝔞 D, ∃ b ∈ S.sec (E - D), f * b = z}

variable (S) in
structure Fibre where
  Λ : Type
  [ring : Ring Λ]
  G : Gauge Λ
  Amb : Type
  [group : AddCommGroup Amb]
  [left : Module S.R Amb]
  [right : Module Λ Amb]
  [comm : SMulCommClass S.R Λ Amb]
  Γ : ℝ → Submodule Λ Amb
  smul_mem {D : ℝ × ℝ} {t : ℝ} {s : S.R} {ξ : Amb} : s ∈ S.sec D → ξ ∈ Γ t → s • ξ ∈ Γ (D.1 + t)
  eq_bot {t : ℝ} : t ≤ 0 → Γ t = ⊥
  len_eq {t : ℝ} : 0 < t → G (Γ t) ⊥ = .ofReal (S.vol * t ^ S.d)

attribute [instance] Fibre.ring Fibre.group Fibre.left Fibre.right Fibre.comm

namespace Fibre
variable (K : Fibre S) {X Y : Submodule K.Λ K.Amb}

abbrev act (s : S.R) : K.Amb →ₗ[K.Λ] K.Amb := DistribSMul.toLinearMap K.Λ K.Amb s

def mul (F : Set S.R) (X : Submodule K.Λ K.Amb) : Submodule K.Λ K.Amb := ⨆ f ∈ F, X.map (K.act f)

def span (𝔞 : ℝ × ℝ → Set S.R) (t : ℝ) : Submodule K.Λ K.Amb := ⨆ D, K.mul (𝔞 D) (K.Γ (t - D.1))

structure IsFlat : Prop where
  tendsto {X Y : Finset ((ℝ × ℝ) × S.R)} (t : ℝ) : (∀ e ∈ X, e.2 ∈ S.sec e.1) → (∀ e ∈ Y, e.2 ∈ S.sec e.1) →
    Tendsto (fun t' => (S.G (⨆ e ∈ X, S.im e.2 ((t, t') - e.1)) (⨆ e ∈ Y, S.im e.2 ((t, t') - e.1))).toReal / t' ^ S.d) atTop
      (𝓝 (K.G (⨆ e ∈ X, (K.Γ (t - e.1.1)).map (K.act e.2)) (⨆ e ∈ Y, (K.Γ (t - e.1.1)).map (K.act e.2))).toReal)
  generate {D : ℝ × ℝ} {t : ℝ} : 0 ≤ D → 0 < t → K.G (K.Γ (D.1 + t)) (K.mul {s | s ∈ S.sec D ∧ ∀ f, Commute s f} (K.Γ t)) = 0
  solve {𝔞 : ℝ × ℝ → Set S.R} {x : S.R} {D : ℝ × ℝ} {t ε : ℝ} : (∀ D, 𝔞 D ⊆ S.sec D) → x ∈ S.sec D → 0 < t →
    K.G ((K.Γ t).map (K.act x)) (K.span 𝔞 (D.1 + t)) < .ofReal (ε * (S.vol * t ^ S.d)) → ∃ b, ∃ τ ∈ S.sec (t, b), x * τ ∈ S.multiples 𝔞 (D + (t, b)) ∧
      ∀ u > 0, .ofReal ((1 - ε) * (S.vol * u ^ S.d)) ≤ K.G ((K.Γ u).map (K.act τ)) ⊥

theorem map_mul (f g : S.R) (X : Submodule K.Λ K.Amb) : X.map (K.act (f * g)) = (X.map (K.act g)).map (K.act f) := by ext; simp [mul_smul]
theorem map_le (h : f ∈ S.sec D) (t) : (K.Γ t).map (K.act f) ≤ K.Γ (D.1 + t) := Submodule.map_le_iff_le_comap.2 fun _ => K.smul_mem h
theorem le_mul (h : f ∈ F) : X.map (K.act f) ≤ K.mul F X := le_iSup₂_of_le f h le_rfl
@[gcongr] theorem mul_mono (h : F ⊆ F') (k : X ≤ Y) : K.mul F X ≤ K.mul F' Y := iSup₂_le fun _ m => (Submodule.map_mono k).trans (K.le_mul (h m))
theorem mul_le (h : F ⊆ S.sec D) (t) : K.mul F (K.Γ t) ≤ K.Γ (D.1 + t) := iSup₂_le fun _ m => K.map_le (h m) t
theorem le_span (h : f ∈ 𝔞 D) (e : t - D.1 = a) : (K.Γ a).map (K.act f) ≤ K.span 𝔞 t := le_iSup_of_le D (e ▸ K.le_mul h)
theorem span_le (h : ∀ D, 𝔞 D ⊆ S.sec D) (t) : K.span 𝔞 t ≤ K.Γ t := iSup_le fun D => by simpa using K.mul_le (h D) (t - D.1)

theorem span_mono (h : ∀ D : ℝ × ℝ, D.1 < t → 𝔞 D ⊆ 𝔟 D) : K.span 𝔞 t ≤ K.span 𝔟 t := iSup_mono fun D => (lt_or_ge D.1 t).elim (fun l => K.mul_mono (h D l) le_rfl)
  fun l => by simp [mul, K.eq_bot (sub_nonpos.2 l)]

theorem ne_top (h : X ≤ K.Γ t) : K.G X Y ≠ ∞ := ne_top_of_le_ne_top (by obtain p | p := le_or_gt t 0 <;> simp [K.eq_bot, K.len_eq, p]) (K.G.mono h bot_le)

theorem sup_eq_zero {Z} : K.G (X ⊔ Y) Z = 0 ↔ K.G X Z = 0 ∧ K.G Y Z = 0 := by simp only [← Gauge.le_closure_iff, sup_le_iff]

theorem map_zero (h : K.G X Y = 0) (f) : K.G (X.map (K.act f)) (Y.map (K.act f)) = 0 := nonpos_iff_eq_zero.1 ((K.G.map_le ..).trans h.le)

theorem mul_zero (h : K.G X Y = 0) (F) : K.G (K.mul F X) (K.mul F Y) = 0 :=
  K.G.iSup_eq_zero.2 fun f => K.G.iSup_eq_zero.2 fun m => K.G.zero_trans (K.map_zero h f) (K.G.eq_zero (K.le_mul m))

theorem map_span (h : ∀ E, ∀ g ∈ 𝔞 E, f * g ∈ 𝔟 (D + E)) (t) : (K.span 𝔞 t).map (K.act f) ≤ K.span 𝔟 (D.1 + t) := by
  conv_lhs => simp only [span, mul, Submodule.map_iSup, ← map_mul]
  exact iSup_le fun E => iSup₂_le fun g m => K.le_span (h E g m) (by simp)

theorem map_comm (h : ∀ x ∈ F, Commute f x) (X) : (K.mul F X).map (K.act f) = K.mul F (X.map (K.act f)) := by
  simp only [mul, Submodule.map_iSup, ← map_mul]; exact biSup_congr fun x m => by rw [(h x m).eq]

theorem theta_span (p : 0 ≤ a) (t) : (K.span 𝔞 t).map (K.act (S.theta (a, 0))) ≤ K.span 𝔞 (a + t) := (Submodule.map_iSup ..).trans_le <| iSup_mono fun D =>
  (K.map_comm (fun _ _ => theta_comm ..) _).trans_le (K.mul_mono le_rfl (add_sub_assoc a t D.1 ▸ K.map_le (IsDenom.theta (D := (a, 0)) ⟨p, le_rfl⟩).mem _))

theorem multiples_le (h : f ∈ S.multiples 𝔞 E) (t) : (K.Γ (t - E.1)).map (K.act f) ≤ K.span 𝔞 t := Submodule.map_le_iff_le_comap.2 fun ξ m =>
  (AddSubgroup.closure_le ((K.span 𝔞 t).toAddSubgroup.comap ((smulAddHom S.R K.Amb).flip ξ))).2
    (by rintro _ ⟨D, f, x, b, y, rfl⟩; exact K.le_span x (by dsimp; ring) ⟨_, K.smul_mem y m, (mul_smul ..).symm⟩) h

theorem exists_finset {ι : Type} {Z : ι → Submodule K.Λ K.Amb} (l : X ≤ K.Γ t) (h : K.G X ((⨆ i, Z i) ⊔ Y) = 0) {ε} (p : 0 < ε) :
    ∃ s : Finset ι, K.G X ((⨆ i ∈ s, Z i) ⊔ Y) < ε := by
  have mono : Monotone fun s : Finset ι => (⨆ i ∈ s, Z i) ⊔ Y := fun _ _ l => sup_le_sup_right (biSup_mono fun _ m => l m) _
  rw [iSup_eq_iSup_finset, iSup_sup, K.G.iSup_right (i := ∅) mono.directed_le (K.ne_top l)] at h
  exact iInf_lt_iff.1 (h.trans_lt p)

abbrev ideal (A : Set (Label n)) : ℝ → Submodule K.Λ K.Amb := K.span (S.eqns A 1)

theorem ideal_le (t) : K.ideal A t ≤ K.Γ t := K.span_le (fun _ _ => And.left) t
theorem map_ideal (h : f ∈ S.sec D) (t) : (K.ideal A t).map (K.act f) ≤ K.ideal A (D.1 + t) := 
  K.map_span (𝔞 := S.eqns A 1) (𝔟 := S.eqns A 1) (fun _ _ m => ⟨S.mul_mem h m.1, m.2.mul_left (S.poly_mem h)⟩) t

variable {K} (flat : K.IsFlat)
include flat

theorem IsFlat.raise (l : D ≤ D') (k : D'.1 < t) (h : ∀ f ∈ F, ∀ s ∈ S.sec (D' - D), f * s ∈ F') : K.G (K.mul F (K.Γ (t - D.1))) (K.mul F' (K.Γ (t - D'.1))) = 0 := by
  have := flat.generate (sub_nonneg.2 l) (sub_pos.2 k)
  rw [Prod.fst_sub, sub_add_sub_cancel'] at this
  refine K.G.zero_trans (K.mul_zero this F) (K.G.eq_zero (iSup₂_le fun f m => ?_))
  conv_lhs => simp only [mul, Submodule.map_iSup, ← map_mul]
  exact iSup₂_le fun s x => K.le_mul (h f m s x.1)

theorem IsFlat.exists_degree (sub : ∀ D, 𝔞 D ⊆ S.sec D) (h : ∀ D E, ∀ f ∈ 𝔞 D, ∀ s ∈ S.sec E, f * s ∈ 𝔞 (D + E)) (t) {ε} (p : 0 < ε) :
    ∃ D : ℝ × ℝ, D.1 < t ∧ ∀ D' ≥ D, D'.1 < t → K.G (K.span 𝔞 t) (K.mul (𝔞 D') (K.Γ (t - D'.1))) < ε := by
  classical
  obtain ⟨s, small⟩ := K.exists_finset (Y := ⊥) (Z := fun D => K.mul (𝔞 D) (K.Γ (t - D.1))) (K.span_le sub t) (K.G.eq_zero le_sup_left) p
  obtain ⟨D, l, big⟩ : ∃ D : ℝ × ℝ, D.1 < t ∧ ∀ E ∈ s, E.1 < t → E ≤ D := by
    clear small
    induction s using Finset.induction with
    | empty => exact ⟨(t - 1, 0), by simp⟩
    | insert E s _ i =>
      obtain ⟨D, l, big⟩ := i
      by_cases k : E.1 < t
      · exact ⟨E ⊔ D, max_lt k l, (Finset.forall_mem_insert ..).2 ⟨fun _ => le_sup_left, fun E m l => le_sup_of_le_right (big E m l)⟩⟩
      · exact ⟨D, l, (Finset.forall_mem_insert ..).2 ⟨(absurd · k), big⟩⟩
  refine ⟨D, l, fun D' le lt => ((K.G.triangle ..).trans (add_le_of_nonpos_right (le_of_eq ?_))).trans_lt small⟩
  simp only [sup_bot_eq, Gauge.iSup_eq_zero]
  exact fun E m => (lt_or_ge E.1 t).elim (fun k => flat.raise ((big E m k).trans le) lt fun f x s y => by simpa using h _ _ f x s y)
    fun l => by simp [mul, K.eq_bot (sub_nonpos.2 l)]

end Fibre
end FormsAsCovers.Blur.Diagonal

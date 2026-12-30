import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Intrinsic.ExpressionOnPlane
import Gln.GaussianModel.RankTwo.SecondReduction.PascalLine.Intrinsic.UnitPreimages
import Gln.GaussianModel.RankTwo.Points.Grid.Action.KroneckerProduct

noncomputable section
namespace RankTwoForms.Integers.Pascal.Intrinsic
open GaussianFoundations Maass Planes Filter Polynomial Matrix
open GaussianFoundations.Motives (Qbar)
open scoped Kronecker

def exchange {N N' : ℕ} (u : Fin N × Fin N') : Fin N × Fin N' := if h : u.2.1 < N ∧ u.1.1 < N' then (⟨_, h.1⟩, ⟨_, h.2⟩) else u

theorem exchange_exchange {N N'} (u : Fin N × Fin N') : exchange (exchange u) = u := by grind [exchange]

theorem exchange_mul {N N'} : let σ : Matrix (Fin N × Fin N') (Fin N × Fin N') Qbar := submatrix 1 exchange id; σ * σ = 1 := by
  ext u v : 1; simp only [submatrix_apply, mul_apply, one_apply, id, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]; simp [exchange_exchange]

def below (N n : ℕ) : Matrix (Fin N) (Fin N) Qbar := diagonal fun u => if u < n then 1 else 0

theorem exchange_outside {N N' n : ℕ} (l : n ≤ N) (l' : n ≤ N') (b : Qbar) (I) : let σ : Matrix (Fin N × Fin N') (Fin N × Fin N') Qbar := submatrix 1 exchange id
    1 ⊗ₖ outside N' b I * σ * below N n ⊗ₖ below N' n = σ * outside N b I ⊗ₖ 1 * below N n ⊗ₖ below N' n := by
  intro σ
  have left (a : Matrix (Fin N × Fin N') (Fin N × Fin N') Qbar) u v : (σ * a) u v = a (exchange u) v := by simp [σ, mul_apply, one_apply]
  have right (a : Matrix (Fin N × Fin N') (Fin N × Fin N') Qbar) u v : (a * σ) u v = a u (exchange v) := by
    simp [σ, mul_apply, one_apply, Function.Involutive.eq_iff exchange_exchange]
  have z {u v : ℕ} (l : v < u) : (taylor b (X ^ v)).coeff u = 0 := coeff_eq_zero_of_natDegree_lt (by simpa)
  ext u v : 1
  simp only [below, diagonal_kronecker_diagonal, mul_diagonal, left, right]
  by_cases h : v.1 < n ∧ v.2 < n
  swap; grind
  rw [show exchange v = _ from dite_eq_left (by omega)]
  congr 1
  unfold exchange; split_ifs <;> simp only [kronecker_apply, kroneckerMap_apply, one_apply, outside, of_apply, Fin.ext_iff] <;> grind

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {M M' : Width τ} [M.Linear] [M'.Linear] (F : Frame W M) (G : Frame W M') {s t ε : ℝ}

theorem rk_step_eq (b) (m : t ∈ Set.Icc 0 1) : rk (step F b t) = b.elim t fun _ => 1 - t := by
  cases b; exacts [F.rk_polys m.1 (by simpa using m.2), rk_step F _ m.1 m.2]

theorem dist_step (b) (m : s ∈ Set.Icc 0 1) (m' : t ∈ Set.Icc 0 1) : dist (step F b s) (step F b t) = |s - t| := by
  wlog l : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm, this m' m (by linarith)]
  rw [abs_of_nonpos (by linarith)]
  cases b
  · rw [dist_of_le (show step F none s ≤ step F none t from F.polys_mono l), rk_step_eq F _ m, rk_step_eq F _ m']; simp
  · rw [dist_comm, dist_of_le (step_anti F _ l), rk_step_eq F _ m, rk_step_eq F _ m']; simp

theorem exists_involution (d : Disjoint F.sites G.sites) {σ : ∀ i, Matrix (Fin (M i) × Fin (M' i)) (Fin (M i) × Fin (M' i)) Qbar} (s : Entries Adm σ)
    (inv : ∀ i, σ i * σ i = 1) : ∃ U : (L.Map Unit Unit)ˣ, (On (F.sites ∪ G.sites)).HasMap U.1 ∧
      ∀ {a e : ∀ i, Matrix (Fin (M i)) (Fin (M i)) Qbar} {a' e' : ∀ i, Matrix (Fin (M' i)) (Fin (M' i)) Qbar}, Entries Adm a → Entries Adm a' →
      Entries Adm e → Entries Adm e' → (∀ᶠ i in τ.𝒰, 1 ⊗ₖ a' i * σ i * e i ⊗ₖ e' i = σ i * a i ⊗ₖ 1 * e i ⊗ₖ e' i) →
        G.act a' * U.1 * (F.act e * G.act e') = U.1 * F.act a * (F.act e * G.act e') := by
  obtain ⟨H, sites, prod⟩ := F.exists_kronecker G d
  have sub {a : ∀ i, Matrix (Fin (M i) × Fin (M' i)) (Fin (M i) × Fin (M' i)) Qbar} (p : Entries Adm a) :
    Entries Adm fun i => (a i).submatrix (M.split M' i) (M.split M' i) := p.submatrix _ _
  have mul {a b c : ∀ i, Matrix (Fin (M.mul M' i)) (Fin (M.mul M' i)) Qbar} (p : Entries Adm a) (q : Entries Adm b) (r : Entries Adm c) : (Entries Adm fun i => a i * b i * c i) ∧
      (H.act fun i => a i * b i * c i) = H.act a * H.act b * H.act c :=
    have k : τ.Poly fun i => Fintype.card (Fin (M.mul M' i)) := by simpa only [Fintype.card_fin] using (M.mul M').poly
    ⟨(p.mul q k).mul r k, by rw [H.act_mul (p.mul q k) r, H.act_mul p q]⟩
  have k := (H.act_mul (sub s) (sub s)).symm
  simp only [submatrix_mul_equiv, inv, submatrix_one_equiv, H.act_one] at k
  refine ⟨⟨_, _, k, k⟩, sites ▸ H.on_act (sub s), fun a a' e e' h => ?_⟩
  have z := sub (e.kronecker e' fun _ _ => Adm.mul)
  have u := mul (sub (Entries.one.kronecker a' fun _ _ => Adm.mul)) (sub s) z
  have key := u.2.symm.trans <| .trans (H.act_congr u.1 (h.mono fun i h => by simp only [submatrix_mul_equiv, h]))
    (mul (sub s) (sub (a.kronecker .one fun _ _ => Adm.mul)) z).2
  rwa [prod _ _ e e', prod _ _ .one a', prod _ _ a .one, F.act_one, G.act_one, one_mul, mul_one] at key

theorem act_below {n x} (q : M.Ratio n t) (y : x ∈ step F none t) :
    (Entries Adm fun i => below (M i) (n i)) ∧ F.act (fun i => below (M i) (n i)) x = x := by
  obtain ⟨a, e⟩ := step_eq_ker F none q (M.ratio_nonneg q)
  have k (N n) : below N n = 1 - outside N (datum.emb (none.getD 0)) (Has (none : Option Fld) n) := by
    ext u w : 1; simp [below, outside, diagonal_apply, one_apply, Fin.ext_iff]; grind
  rw [e, Lin.Map.mem_preimage, Lin.Sub.mem_bot] at y
  simp only [k]
  refine ⟨Entries.one.sub a, ?_⟩
  simpa only [sub_add_cancel, F.act_one, Lin.Map.add_apply, y, add_zero, Lin.Map.one_apply] using
    DFunLike.congr_fun (F.act_add (Entries.one.sub a) a).symm x

theorem exists_exchange (d : Disjoint F.sites G.sites) : ∃ U : (L.Map Unit Unit)ˣ, (On (F.sites ∪ G.sites)).HasMap U.1 ∧
    ∀ b {k n t t' v v'}, M.Ratio k t → M'.Ratio k t' → M.Ratio n v → M'.Ratio n v' → v < 1 → v' < 1 →
      step F b t ⊓ (step F none v ⊓ step G none v') ≤ back U (step G b t') := by
  refine (exists_involution F G d (σ := fun _ => submatrix 1 exchange id) (Entries.one.submatrix _ _) fun _ => exchange_mul).imp fun U => .imp_right ?_
  intro key b k n t t' v v' r r' q q' l l' x m
  simp only [Lin.Sub.mem_inf] at m
  obtain ⟨e, y⟩ := act_below F q m.2.1; obtain ⟨e', y'⟩ := act_below G q' m.2.2
  obtain ⟨a, h⟩ := step_eq_ker F b r (M.ratio_nonneg r); obtain ⟨a', h'⟩ := step_eq_ker G b r' (M'.ratio_nonneg r')
  replace key := DFunLike.congr_fun (key a a' e e' <| by
    filter_upwards [M.le_len q l, M'.le_len q' l'] with i l l'
    exact exchange_outside (by simpa [Width.len] using l) (by simpa [Width.len] using l') _ _) x
  rw [h, Lin.Map.mem_preimage, Lin.Sub.mem_bot] at m
  simpa only [Lin.Map.mul_apply, y, y', m.1, map_zero, back_apply, h', Lin.Map.mem_preimage, Lin.Sub.mem_bot] using key

theorem exists_flip (d : Disjoint F.sites G.sites) (p : 0 < M'.scale) (e : ε ∈ Set.Ioc 0 1) (near : |M.scale / M'.scale - 1| ≤ ε) :
    ∃ U : (L.Map Unit Unit)ˣ, (On (F.sites ∪ G.sites)).HasMap U.1 ∧ ∀ b, ∀ t ∈ Set.Icc (0 : ℝ) 1, dist (step F b t) (back U (step G b t)) ≤ 12 * ε := by
  refine (exists_exchange F G d).imp fun U => .imp_right fun h b t m => ?_
  have r {t} (z : 0 ≤ t) : M'.Ratio (M.len t) (t * (M.scale / M'.scale)) := mul_div_assoc t .. ▸
    (Tendsto.div (M.ratio_N (M.ratio_len z)) M'.ratio_scale p.ne').congr fun i => div_div_div_cancel_right₀ (mod_cast ((Width.N τ).pos i).ne') ..
  generalize M.scale / M'.scale = ρ at *
  obtain ⟨⟨e, e'⟩, ⟨lo, hi⟩, t₀, t₁⟩ := And.intro e (And.intro (abs_le.1 near) m)
  have z : 0 ≤ 1 - ε := by linarith
  have w : 0 ≤ (1 - ε) * ρ ∧ (1 - ε) * ρ < 1 ∧ 1 - 2 * ε ≤ (1 - ε) * ρ := by and_intros <;> nlinarith
  replace h := h b (M.ratio_len (mul_nonneg t₀ z)) (r (mul_nonneg t₀ z)) (M.ratio_len z) (r z) (by linarith) w.2.1
  have key {M : Width τ} [M.Linear] (F : Frame W M) {v : ℝ} (z : 0 ≤ v) (l : v ≤ 1) (X) : exc X (step F none v) ≤ 1 - v ∧ dist (step F b t) (step F b (t * v)) ≤ 1 - v :=
    ⟨(excess_mono₃ le_top le_rfl).trans_eq (by rw [excess_of_ge₂ le_top, rk_step_eq F _ ⟨z, l⟩]; simp),
      by rw [dist_step F b m ⟨by positivity, by nlinarith⟩, abs_of_nonneg] <;> nlinarith⟩
  obtain ⟨a, a'⟩ := key F z (by linarith) (step F b t); obtain ⟨c, c'⟩ := key G w.1 w.2.1.le (step F b t)
  rw [dist_comm, ← dist_back (U := U), ← mul_assoc] at c'
  rw [dist_eq_two_mul_excess, show rk (back U (step G b t)) = _ from (U.1.rk_image_eq _ (bijective_unit U).1).symm.trans (congrArg _ ((back U).left_inv _)),
    rk_step_eq F b m, rk_step_eq G b m]
  have := (excess_triangle₄ ..).trans (add_le_add ((excess_mono₃ le_rfl h).trans ((excess_inf_le₂ ..).trans
    (add_le_add ((excess_le_dist₂ ..).trans a') ((excess_inf_le₂ ..).trans (add_le_add a c))))) ((excess_le_dist₂ ..).trans c'))
  linarith [w.2.2]

end RankTwoForms.Integers.Pascal.Intrinsic

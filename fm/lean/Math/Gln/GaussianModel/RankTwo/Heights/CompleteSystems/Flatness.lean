import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.ColengthUniqueness
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.IndependentExponents

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Filter Topology

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} {N M : Space K P} {Y J : K.Mod Unit} {c l Λ ε : ℝ} {τ : Kind}

theorem share_add_le (w : Weight P) [w.IsMean] (n : N.Valid) (m : M.Valid) (d : Disjoint N.sites M.sites) (i : Y ≤ N.lat) (j : J ≤ M.lat)
    (y : Lies N.sites Y) (o : Lies M.sites J) (p : 0 ≤ l) (h : Tendsto (fun z => len Y (N.vanish (fun _ => l) z)) w.ae (𝓝 c)) :
    N.share w (fun _ => l) Y + M.share w (fun _ => l - N.share w (fun _ => l) Y) J ≤ (N * M).share w (fun _ => l) (N.lat * J ⊔ Y * M.lat) := by
  have := n.lies; have := m.lies; have r := n.rank_pos; have r' := m.rank_pos
  have := Space.mul_le_lat n m d le_rfl j n.lies o; have := Space.mul_le_lat n m d i le_rfl y m.lies
  have b : Bdd fun z => len Y (N.vanish (fun _ => l) z) := bdd_len ..
  let t z := l - len Y (N.vanish (fun _ => l) z) / N.rank
  have bt : Bdd t := by fun_prop
  have point (z) : N.rank * len J (M.vanish t z) ≤ len (N.lat * J) ((N * M).vanish (fun _ => l) z ⊔ Y * M.lat) := by
    have a := n.kernel_on z; have a' := m.kernel_on z
    have top : len Y (N.vanish (fun _ => l) z) ≤ l * N.rank := (len_mono_left i _ ⟨l, twist_le_vanish_const ..⟩).trans
      (by rw [vanish_apply, len_target _ _ p, span_lat, n.rank_eq])
    have gain := mul_len_le_len_mul (I := Y ⊔ twist l N.lat ⊔ sub (N.kernel z)) (N := N.lat ⊔ sub (N.kernel z)) (l := l) (t := t z)
      (sup_le_sup_right (sup_le i (twist_le _ p)) _) (sup_le_sup_right j (sub (M.kernel z))) (by simp [sup_assoc])
      (sub_nonneg.2 ((div_le_iff₀ r).2 top)) (sub_le_self _ (div_nonneg (len_nonneg ..) r.le)) (by simpa [n.rank_eq]) (by simpa [m.rank_eq])
      (by simp [sup_assoc, len_sup, n.rank_eq, t, mul_div_cancel₀ _ r.ne', vanish_apply]) (by sites)
    rw [← len_smul_targets a' (On.compl a d.symm) (by within) (by within)] at gain
    simp only [lat_sup_sub, n.rank_eq, Hom.map_sup, twist_sub, len_sup_of_le (le_sup_right (b := sub (M.kernel z)))] at gain
    refine gain.trans_eq (congrArg (len _) ?_)
    rw [Space.vanish, vanish_apply, Space.lat_mul n m d, ← mul_eq_smul, sup_mul_eq, twist_mul]; simp only [Space.mul_kernel, Lin.Sub.pow_unit, Hom.map_sup]; ac_rfl
  have bJ := bdd_len J (M.vanish t)
  have mean := w.mono point (by fun_prop) (bdd_len ..)
  have sum := w.lenShare_sup ((N * M).vanish fun _ => l) (N.lat * J) (Y * M.lat)
  rw [(n.mul m d).lenShare_eq, (n.mul m d).lenShare_eq, Space.share_mul_right n m d _ _ (by sites)] at sum
  have null : (w fun z => |len Y (N.vanish (fun _ => l) z) - c|) = 0 := 
    (w.eq_zero_iff fun _ => abs_nonneg _).2 fun ε p => (Metric.tendsto_nhds.1 h ε p).mono fun _ => le_of_lt
  have hc : c = N.rank * N.share w (fun _ => l) Y := by
    have := (w.abs_sub_le b (.const c)).trans null.le
    rw [← n.lenShare_eq]; exact (by simpa [sub_eq_zero] using this : w _ = c).symm
  have lip := w.lenShare_vanish_le_add M.lat M.kernel (fun _ => l - N.share w (fun _ => l) Y) t J
  have rest : (w fun z => max (l - N.share w (fun _ => l) Y - t z) 0 * exc (span J) (M.kernel z)) ≤ w fun z => |len Y (N.vanish (fun _ => l) z) - c| / N.rank * M.rank :=
    w.mono fun z => mul_le_mul (max_le ((le_div_iff₀ r).2 (le_trans (by simp only [t, hc]; apply le_of_eq; field_simp; ring) (le_abs_self _))) (by positivity))
      (by rw [← m.rank_eq z]; gcongr; exact (span.mono j).trans (span_lat _).le) (exc_nonneg ..) (by positivity)
  rw [Weight.mul_const, Weight.div_const, null, zero_div, zero_mul] at rest
  rw [m.lenShare_eq] at lip; rw [Weight.const_mul] at mean
  simp only [Space.mul_rank, Weight.lenShare] at sum lip
  exact le_of_mul_le_mul_left (by nlinarith) (mul_pos r r')

namespace Frames
variable (𝓕 : Frames 𝓢)

def deep (τ : Kind) : Filter (Frame K P × K.Mod Unit) :=
  (𝓕.frames τ.a τ.b).comap Prod.fst ⊓ ⨅ ε > 0, 𝓟 {y | y.2 ≤ y.1.lat ∧ y.1.lat ≲ y.2 ∧ y.1.defect 𝓢 τ.m τ.k y.2 ≤ ε}

theorem eventually_deep {p : Frame K P × K.Mod Unit → Prop} : (∀ᶠ y in 𝓕.deep τ, p y) ↔
    ∃ ε > 0, ∀ᶠ X in 𝓕.frames τ.a τ.b, ∀ Y ≤ X.lat, X.lat ≲ Y → X.defect 𝓢 τ.m τ.k Y ≤ ε → p (X, Y) := by
  rw [deep, (((basis_sets _).comap _).inf (hasBasis_biInf_principal' (p := fun ε : ℝ => ε > 0)
    (fun x p y q => ⟨min x y, lt_min p q, by simp +contextual, by simp +contextual⟩) ⟨1, one_pos⟩)).eventually_iff]
  exact ⟨fun ⟨⟨S, ε⟩, ⟨s, e⟩, h⟩ => ⟨ε, e, mem_of_superset s fun X m Y i w d => h ⟨m, i, w, d⟩⟩, fun ⟨ε, e, h⟩ => ⟨⟨_, ε⟩, ⟨h, e⟩, fun y ⟨h, i, w, d⟩ => h _ i w d⟩⟩

variable (v : τ.Valid) (o : τ.k ≤ l)
include v o

theorem spread {S} (s : S ∈ 𝓕.deep τ) (e : 0 < ε) : ∀ᶠ p in 𝓕.deep τ, ∃ q ∈ S, ∃ r ∈ S,
    letI σ (y : Frame K P × K.Mod Unit) := y.1.share 𝓢.g (fun _ => l) y.2
    q.1.len q.1.lat q.2 + r.1.len r.1.lat r.2 ≤ 2 * p.1.len p.1.lat p.2 + ε ∧ σ q + σ r ≤ 2 * σ p + ε ∧
      σ q + p.1.share 𝓢.g (fun _ => l - σ p) p.2 ≤ σ p + ε := by
  obtain ⟨δ, δ0, s⟩ := 𝓕.eventually_deep.1 s
  obtain ⟨η, η0, hη⟩ := exists_pos_mul_lt (lt_min δ0 e) 7
  obtain ⟨η₁, η₂⟩ := lt_min_iff.1 hη
  obtain ⟨H, H0, hm, hl⟩ := exists_height τ.m l
  have hk := o.trans hl; have l0 := v.k.trans o
  obtain ⟨𝒳, late, twins⟩ := 𝓕.colength_multiples_le_of_auxiliary_factor v.a v.b H0 η0 ((𝓕.eventually_base v.a v.b s).and (𝓕.spans v.a v.b H0 η0))
  refine 𝓕.eventually_deep.2 ⟨η, η0, ?_⟩
  filter_upwards [eventually_all late, eventually_valid] with X₀ all x₀ Y₀ i₀ w₀ small
  obtain ⟨X, J, x, same, -, oJ, i, w, ln, sh⟩ := x₀.exists_copy Y₀ Set.countable_empty
  specialize i i₀; specialize w w₀
  obtain ⟨T, X', Y, g, t, dT, ⟨mem, R₁, spans⟩, x', i', oY, sh', rigid, u, d', R, r, r', rel, near⟩ := twins X (all X same x) X₀ (all X₀ rfl x₀) Y₀ i₀ w₀
  obtain ⟨c, rigid⟩ := rigid l l0
  dsimp only at mem spans
  have z := t.smul x.1 dT; have n := z.smul x'.1 d'
  have j : J * T.lat ≤ (X.toSpace • T).lat := Space.mul_le_lat x.1 t.1 dT i le_rfl oJ t.lies
  have oj : Lies (X.toSpace • T).sites (J * T.lat) := Lies.mul (Lies.inl oJ) (Lies.inr t.lies)
  have shJ (w e) : (X.toSpace • T).share w e (J * T.lat) = X₀.share w e Y₀ := (Space.share_mul_right x.1 t.1 dT w e (by sites)).trans (sh w e)
  obtain ⟨r₁, r₁', o₁ : Lies (X.toSpace • T).sites R₁, rel₁, up⟩ := spans
  specialize up J i w (by sites)
  generalize X.toSpace • T = Z at *; generalize J * T.lat = J₁ at *
  clear twins all s late
  have gain := share_add_le 𝓢.g x'.1 z.1 d' i' j oY oj l0 rigid
  have := x'.lies; have := z.lies
  have a : X'.lat * (J₁ ⊔ R₁) ≤ (X'.toSpace • Z).lat := Space.mul_le_lat x'.1 z.1 d' le_rfl (sup_le j r₁) x'.lies (by sites)
  have b₀ : Y * Z.lat ≤ (X'.toSpace • Z).lat := Space.mul_le_lat x'.1 z.1 d' i' le_rfl oY z.lies
  have b := sup_le b₀ r
  have a' : (X'.toSpace • Z).lat ≲ X'.lat * (J₁ ⊔ R₁) := by rw [Frame.lat_smul x'.1 z d']; exact Within.mul (.refl _) (by within)
  have b' : (X'.toSpace • Z).lat ≲ Y * Z.lat ⊔ R := by within
  have shA (w e) (_ : Bdd e) : (X'.toSpace • Z).share w e (X'.lat * (J₁ ⊔ R₁)) ≤ X₀.share w e Y₀ + Z.share w e R₁ :=
    (Space.share_mul_left x'.1 z.1 d' w e (by sites)).trans_le (shJ w e ▸ z.share_sup_le ..)
  have shB (w e) (_ : Bdd e) : (X'.toSpace • Z).share w e (Y * Z.lat ⊔ R) ≤ X₀.share w e Y₀ + (X'.toSpace • Z).share w e R := by
    rw [← sh', ← Space.share_mul_right x'.1 z.1 d' w e (X := Y) (by sites)]; exact n.share_sup_le ..
  rw [← u.len_mul x' (by sites) (by sites) (by within), ln] at up
  replace gain := gain.trans (n.share_mono 𝓢.g (Y := X'.lat * (J₁ ⊔ R₁) ⊔ (Y * Z.lat ⊔ R)) (sup_le_sup (by gcongr; exact le_sup_left) le_sup_left) fun _ => le_refl l)
  rw [sh', shJ] at gain
  have := u.lies; have := u.lat_le
  replace up := (n.len_mono le_rfl (by gcongr : _ ≤ X'.lat * (J₁ ⊔ R₁)) (Within.mul (.refl _) (by within))).trans up
  have top : lat g * Z.lat ≤ (X'.toSpace • Z).lat := Space.mul_le_lat x'.1 z.1 d' u.lat_le le_rfl u.lies z.lies
  generalize X'.lat * (J₁ ⊔ R₁) = A at *; generalize Y * Z.lat ⊔ R = B at *
  have div (C) (i : C ≤ A ⊔ B) (w : (X'.toSpace • Z).lat ≲ C) : ∃ q ∈ S, q.1.len q.1.lat q.2 = (X'.toSpace • Z).len (lat g * Z.lat) C ∧
      q.1.share 𝓢.g (fun _ => l) q.2 ≤ (X'.toSpace • Z).share 𝓢.g (fun _ => l) C + η := by
    obtain ⟨J, j, j', eq, share⟩ := u.exists_div x' z d' (i.trans (sup_le a b)) w H0.le
    refine ⟨(Z, J), mem J j j' ?_, eq, share _ _ (.inr rfl) fun _ => ⟨l0, hl⟩⟩
    have sum := (n.defect_mono 𝓢 i le_rfl le_rfl).trans (n.defect_sup_le 𝓢 τ.m τ.k A B)
    have rel := (n.defect_mono 𝓢 (le_refl R) hm hk).trans rel; have rel₁ := (z.defect_mono 𝓢 (le_refl R₁) hm hk).trans rel₁
    unfold Frame.defect at sum rel rel₁ small ⊢
    linarith [share _ (fun z => τ.m (𝓢.plane z)) (.inl rfl) fun _ => ⟨v.m _, hm _⟩, share _ (fun _ => τ.k) (.inr rfl) fun _ => ⟨v.k, hk⟩,
      shA 𝓢.w _ (τ.m.bdd 𝓢.plane), shB 𝓢.w _ (τ.m.bdd 𝓢.plane), shA 𝓢.g _ (.const τ.k), shB 𝓢.g _ (.const τ.k)]
  obtain ⟨q, mq, cq, σq⟩ := div (A ⊓ B) inf_le_sup (by within)
  obtain ⟨r, mr, cr, σr⟩ := div (A ⊔ B) le_rfl (by within)
  have := n.share_submodular 𝓢.g (fun _ => l) A B; have := shA 𝓢.g _ (.const l); have := shB 𝓢.g _ (.const l)
  have := (n.gauss_le 𝓢 τ.m l R).trans ((n.defect_mono 𝓢 le_rfl hm hl).trans rel)
  have := (z.gauss_le 𝓢 τ.m l R₁).trans ((z.defect_mono 𝓢 le_rfl hm hl).trans rel₁)
  exact ⟨q, mq, r, mr, by linarith [n.len_submodular (lat g * Z.lat) A B], by linarith, by linarith⟩

theorem le_len_add {b : ℝ} (pos : 0 < Λ) (h : ∀ θ ∈ Set.Icc 0 (l - τ.k), b ≤ 𝓕.colength (τ.raise θ) + Λ * (l - τ.k - θ)) (e : 0 < ε) :
    ∀ᶠ y in 𝓕.deep τ, b - ε ≤ y.1.len y.1.lat y.2 + Λ * y.1.share 𝓢.g (fun _ => l) y.2 := by
  refine eventually_of_spread (l := l) (𝓕.eventually_deep.2 ⟨1, one_pos, eventually_valid.mono fun X x Y i _ _ =>
    ⟨⟨x.share_nonneg _ _ Y, (x.share_le _ i fun _ => v.k.trans o).trans (by simp)⟩, x.len_nonneg ..⟩⟩) pos (fun d d0 => ?_) (fun S s η => 𝓕.spread v o s) e
  obtain ⟨δ, δ0, hδ⟩ := exists_pos_mul_lt (half_pos d0) Λ
  have (n : ℕ) : ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ᶠ X in 𝓕.frames τ.a τ.b, ∀ Y ≤ X.lat, X.lat ≲ Y → X.defect 𝓢 τ.m (τ.k + n * δ) Y ≤ 2 * η →
      𝓕.colength (τ.raise (n * δ)) ≤ X.len X.lat Y + d / 2 := by
    obtain ⟨η, p, h⟩ := 𝓕.colength_le (v.raise (θ := n * δ) (by positivity)) (half_pos d0)
    filter_upwards [Ioo_mem_nhdsGT (half_pos p)] with y m using h.mono fun X h Y i w s => h Y i w (s.trans (by linarith [m.2]))
  obtain ⟨η, all, η0⟩ := (((Set.finite_Iic ⌊(l - τ.k) / δ⌋₊).eventually_all.2 fun n _ => this n).and self_mem_nhdsWithin).exists
  refine ⟨η, η0, 𝓕.eventually_deep.2 ⟨η, η0, ?_⟩⟩
  filter_upwards [(Set.finite_Iic _).eventually_all.2 all, eventually_valid] with X all x Y i w small sh
  have σ0 := x.share_nonneg 𝓢.g (fun _ => l) Y
  generalize X.share 𝓢.g (fun _ => l) Y = σ at *
  have hi : max (l - τ.k - σ) 0 ≤ l - τ.k := max_le (by linarith) (by linarith)
  have n₁ := (le_div_iff₀ δ0).1 (Nat.floor_le (by positivity : 0 ≤ max (l - τ.k - σ) 0 / δ))
  have n₂ := (le_max_left ..).trans_lt ((div_lt_iff₀ δ0).1 (Nat.lt_floor_add_one (max (l - τ.k - σ) 0 / δ)))
  have := all ⌊max (l - τ.k - σ) 0 / δ⌋₊ (Nat.floor_mono (by gcongr)) Y i w <| by
    rcases le_max_iff.1 n₁ with n | n
    · exact (add_le_add ((x.points_le 𝓢 ..).trans small) ((x.share_mono 𝓢.g le_rfl fun _ => by linarith).trans sh)).trans (two_mul η).ge
    · exact (x.defect_mono 𝓢 le_rfl le_rfl (by linarith)).trans (small.trans (by linarith))
  linarith [h _ ⟨by positivity, n₁.trans hi⟩, mul_le_mul_of_nonneg_left n₂.le pos.le]

end Frames
end RankTwoForms.Heights.Complete

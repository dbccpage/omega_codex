import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.LeadingTerms
import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.ReadingSections

noncomputable section
namespace SteinbergForms.Filling.Stokes.Spiked
open GaussianFoundations Maass RankTwoForms MeasureTheory MulOpposite Filter Topology Set SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop (Deep Small deep_zero_iff)
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L : Setting K (m + 1) Γ G} {A : Leaf.Annulus} {W : Walls m} [m.AtLeastTwo] [F : Fence W]
  {D : Divisor (m + 1)} {X : Region L} {c : Fin 2 → Rim} {g : Geometry X.A c} {s : ℕ → SmallCircleFamily g} {w ρ lo hi θ : ℝ} {Q : ℕ × ℕ → ℕ} {S T : ℕ × ℕ → L.Fun}
  {u u' : Fin 2 × Bool → ℝ} {f f' : ℝ → ℝ} {p : Fin 2} {v : ℕ × ℕ → Bop K} {P : Spiked X s w}
open ValuedField
open Lin.Sub (inter le_inter_iff)

theorem side_times : P.side p (times S v) = fun i => P.side p S i * v i := by ext1; simp [side, times, mul_assoc]
theorem side_add : P.side p (S + T) = fun i => P.side p S i + P.side p T i := by ext1; simp [side, mul_add]

namespace Profile

theorem mono (h : P.Profile W D ρ Q f p S) (l : ∀ t, f' t ≤ f t) : P.Profile W D ρ Q f' p S :=
  ⟨h.1, h.2, h.3.mono fun _ h j => (h j).weaken fun _ _ => negPower_anti (add_le_add_right (l _) _)⟩

theorem times (h : P.Profile W D ρ Q f p S) (d : ∀ᶠ i in P.𝒰, Deep θ (v i)) : P.Profile W D ρ Q (θ + f ·) p (times S v) :=
  ⟨fun t => (h.1 (t - θ)).mp (d.mono fun _ d h => ⟨by simp [Stokes.times, h.1], h.2.smul (by simpa using deep_iff_nnnorm_le_power.1 d)⟩), side_times (P := P) ▸ h.2.mul (Stokes.limited d),
    h.3.mp (d.mono fun _ d h j => (h j).shift d fun _ _ => by linarith)⟩

theorem add (h : P.Profile W D ρ Q f p S) (k : P.Profile W D ρ Q f p T) : P.Profile W D ρ Q f p (S + T) :=
  ⟨fun t => (h.1 t).mp ((k.1 t).mono fun _ k h => ⟨by simp [h.1, k.1], h.2.add k.2⟩), side_add (P := P) ▸ h.2.add k.2, h.3.mp (k.3.mono fun _ k h j => (h j).add (k j))⟩

theorem sup (h : P.Profile W D ρ Q f p S) (k : P.Profile W D ρ Q f p T) : ∃ U, P.Profile W D ρ Q f p U ∧
    (limitBoundedOperator P.pow (P.side p U)).lattice = (limitBoundedOperator P.pow (P.side p S)).lattice ⊔ (limitBoundedOperator P.pow (P.side p T)).lattice := by
  have := (limitBoundedOperator P.pow (P.side p S)).lattice_within_ball 0; have := (limitBoundedOperator P.pow (P.side p T)).lattice_within_ball 0
  obtain ⟨_, e⟩ := Bop.exists_lattice ((limitBoundedOperator P.pow (P.side p S)).lattice ⊔ (limitBoundedOperator P.pow (P.side p T)).lattice)
  obtain ⟨a, b, na, nb, rfl⟩ := Bop.lattice_le_sup₂_iff.1 e.le
  obtain ⟨x, t, la, lb⟩ := exists_thin ((eventually_lift P.pow (deep_zero_iff.2 na)).and (eventually_lift P.pow (deep_zero_iff.2 nb)))
  obtain ⟨u, du, eu⟩ := la t; obtain ⟨v, dv, ev⟩ := lb t
  have := h.2; have := k.2; have := Stokes.limited du; have := Stokes.limited dv
  refine ⟨_, ((h.times du).add (k.times dv)).mono (by simp), ?_⟩
  rw [side_add, side_times, side_times, limitBoundedOperator_add P.pow, limitBoundedOperator_mul P.pow, limitBoundedOperator_mul P.pow, eu, ev, ← mul_assoc, ← mul_assoc, ← add_mul, t.lattice_mul P.pow, e]

end Profile

variable (P) (pole : D ∈ poles W)

def above (u : Fin 2 × Bool → ℝ) : P.pow.K.Mod Unit := P.frame pole ⊓ inter fun p => (Bop.val (P.π p)).submodulePreimage (ball (u p))

def window (p : Fin 2) (u : Fin 2 × Bool → ℝ) : P.pow.K.Mod Unit := twist (-u (p, false)) ((Bop.val (P.π (p, false))).act (P.above pole u))

theorem le_above {a : Bop P.pow.K} : a.lattice ≤ P.above pole u ↔ a.lattice ≤ P.frame pole ∧ ∀ p, Deep (u p) (P.π p * a) := by
  simp only [above, le_inf_iff, le_inter_iff, Bop.deep_iff, lattice_mul, act_le_iff]

theorem above_bounded (u) : P.above pole u ≲ ball 0 := (inf_le_left.trans (P.frame_le pole)).within

theorem move_window {e : Equiv.Perm Site} (h : ∀ s ∈ L.sites ∪ X.sites, e s = s) (p u) : move e (P.window pole p u) = P.window pole p u := by
  have this {e : Equiv.Perm Site} (h : ∀ s ∈ L.sites ∪ X.sites, e s = s) : move e (P.window pole p u) ≤ P.window pole p u := by
    have fix (p) : e • P.π p = P.π p := (on_limitBoundedOperator _ (.of_forall fun i => .sum fun j _ => ((P.blocks i).on j).mul (FineListLimitData.on_indicator ..))).fixed h
    obtain ⟨a, k⟩ := Bop.exists_lattice _ (P.above_bounded pole u)
    obtain ⟨x, y⟩ := (P.le_above pole).1 k.le
    refine le_trans (le_of_eq ?_) ((twist _).mono (act_mono _ ((P.le_above pole (a := e • a)).2
      ⟨by simpa using ((move e).mono x).trans (P.move_frame pole h), fun p => ((y p).perm e).of_eq (by rw [smul_mul', fix])⟩)))
    rw [window, ← k, ← lattice_mul, ← lattice_mul]; nth_rw 2 [← fix]; rw [← smul_mul', Bop.lattice_perm, move_twist]
  exact (this h).antisymm (by simpa using (move e).mono (this (e := e⁻¹) fun s k => Equiv.Perm.inv_eq_iff_eq.2 (h s k).symm))

theorem window_le (p u) : P.window pole p u ≤ ball 0 := twist_le_iff.2 (by simpa [above] using act_le_iff.2 (le_inter_iff.1 (inf_le_right : P.above pole u ≤ _) (p, false)))

variable {P} in
theorem profile (w : P.Within W D 0 S) (sharp : ∀ t, P.Sharp W Q t S) (pole : D ∈ poles W) (d : ∀ᶠ i in P.𝒰, Deep 0 (v i))
    (h : ∀ᶠ i in P.𝒰, (op (v i) • S i).IsBoundedByPow univ (g.core W (Q i)) fun z => pw (low z D + (s i.1).weight u z.base)) (p t) :
    P.Profile W D 1 Q (fun x => t + (u (p, false) + corner (Geometry.lo u p) (g.hi u p) x)) p (times (times S v) fun _ => (Bop.power K t).1) ∧
      (limitBoundedOperator P.pow (P.side p (times (times S v) fun _ => (Bop.power K t).1))).lattice = twist t ((Bop.val (P.π (p, false))).act (P.lim S * limitBoundedOperator _ v).lattice) := by
  have := limited d; have r := limited (w.deep pole)
  have l : Limited P.𝒰 (P.side p S) := (P.limited_part _).mul r
  refine ⟨Profile.times ⟨fun t => (sharp t).mp (d.mono fun _ d h => ⟨by simp [times, h.1], (Stable.isSection ..).smul h.2 (deep_zero_iff.1 d)⟩), side_times (P := P) ▸ l.mul this,
    h.mono fun i h j => (h.onto (sep_subset ..)).weaken fun z k => by rw [(s i.1).weight_of_mem_annulus u (by simpa using k.2)]⟩ (.of_forall fun _ => .power t), ?_⟩
  rw [side_times, side_times, limitBoundedOperator_mul P.pow, limitBoundedOperator_mul P.pow, lim_power, ← commute_power, show limitBoundedOperator _ (P.side p S) = P.π _ * P.lim S from limitBoundedOperator_mul _ (P.limited_part _) r]
  simp [lattice_mul]

theorem exists_multiple {R : ℕ × ℕ → Bop K → Prop} (top : (P.lim S).lattice = P.frame pole) (h : ∀ v : ℕ × ℕ → Bop K, (∀ᶠ i in P.𝒰, Deep 0 (v i)) →
    (∀ p, Deep (u p) (P.π p * (P.lim S * limitBoundedOperator _ v))) → ∀ᶠ x in thins P.𝒰, ∀ᶠ i in P.𝒰, R i (v i * x i)) :
    ∃ v, (∀ᶠ i in P.𝒰, Deep 0 (v i)) ∧ (P.lim S * limitBoundedOperator _ v).lattice = P.above pole u ∧ ∀ᶠ i in P.𝒰, R i (v i) := by
  obtain ⟨a, e⟩ := Bop.exists_lattice _ (P.above_bounded pole u)
  obtain ⟨b, n, rfl⟩ := Bop.lattice_le_iff.1 (e.trans_le (inf_le_left.trans top.ge))
  obtain ⟨x, t, l⟩ := exists_thin (eventually_lift P.pow (deep_zero_iff.2 n))
  obtain ⟨v, d, l⟩ := l t
  rw [← t.lattice_mul P.pow, mul_assoc, ← l] at e
  obtain ⟨y, t, h⟩ := exists_thin (h v d ((P.le_above pole).1 e.le).2)
  exact ⟨_, d.mp (t.deep.mono fun _ b a => a.mul b), by rw [limitBoundedOperator_mul _ (limited d) (limited t.deep), ← mul_assoc, t.lattice_mul P.pow, e], h⟩

theorem exists_pair (top : (P.lim S).lattice = P.frame pole) (u u' p θ) : ∃ v v' : ℕ × ℕ → Bop K, (∀ᶠ i in P.𝒰, Deep 0 (v i)) ∧ (∀ᶠ i in P.𝒰, Deep 0 (v' i)) ∧
    (∀ p, Deep (u p) (P.π p * (P.lim S * limitBoundedOperator _ v))) ∧ (∀ p, Deep (u' p) (P.π p * (P.lim S * limitBoundedOperator _ v'))) ∧
      Deep θ (P.π (p, false) * (P.lim S * (limitBoundedOperator _ v * (Bop.power _ (-u (p, false))).1 - limitBoundedOperator _ v' * (Bop.power _ (-u' (p, false))).1))) ∧
      twist (-u (p, false)) ((Bop.val (P.π (p, false))).act (P.lim S * limitBoundedOperator _ v).lattice) = P.window pole p u ⊓ (P.window pole p u' ⊔ ball θ) := by
  choose v d e _ using fun u => P.exists_multiple pole (R := fun _ _ => True) (u := u) top (by simp)
  have scale (a : Bop P.pow.K) (t) : ((Bop.power _ t).1 * (P.π (p, false) * a)).lattice = twist t ((Bop.val (P.π (p, false))).act a.lattice) := by simp [lattice_mul]
  obtain ⟨a, k⟩ := Bop.exists_lattice _ ((inf_le_left (b := P.window pole p u' ⊔ ball θ)).trans (P.window_le pole p u)).within
  obtain ⟨one, two⟩ := le_inf_iff.1 k.le
  rw [window, ← e, ← scale] at one two
  obtain ⟨b, nb, rfl⟩ := Bop.lattice_le_iff.1 one
  obtain ⟨b', r, nb', nr, eq⟩ := (Bop.lattice_le_sup₂_iff (b' := (Bop.power _ θ).1)).1 (two.trans (sup_le_sup_left (by simp [Bop.lattice]) _))
  have lift (u) {b : Bop _} (n : ‖b‖ ≤ 1) := eventually_lift P.pow ((deep_lim P.pow (d u)).mul (deep_zero_iff.2 n) (add_zero 0).ge)
  obtain ⟨x, t, l, l'⟩ := exists_thin ((lift u nb).and (lift u' nb'))
  obtain ⟨y, dy, l⟩ := l t; obtain ⟨y', dy', l'⟩ := l' t
  have heights (u) {b : Bop _} (n : ‖b‖ ≤ 1) := ((P.le_above pole (u := u) (a := P.lim S * (limitBoundedOperator _ (v u) * b * limitBoundedOperator _ x))).1 (by
    rw [← mul_assoc, t.lattice_mul P.pow, ← mul_assoc, ← e]; exact Bop.lattice_mul_le _ n)).2
  refine ⟨y, y', dy, dy', l ▸ heights u nb, l' ▸ heights u' nb', (((Deep.power θ).mul (deep_zero_iff.2 nr) le_rfl).mul (deep_lim P.pow t.deep)).of_eq ?_, ?_⟩
  · rw [l, l', ← sub_eq_of_eq_add' eq]
    simp only [mul_sub, sub_mul, mul_assoc (Bop.power ..).1]; simp only [(commute_power ..).eq, mul_assoc]
  · rw [← k, l, ← mul_assoc, t.lattice_mul P.pow, ← scale]; simp only [mul_assoc]

variable (deg : ∀ k, D.deg k < w) (w0 : 0 < w)
include deg w0

theorem len_window {α : Type} (t : Finset α) (u : α → _) (h : ∀ a ∈ t, (∀ q, g.mass (u a) q < w) ∧ lo ≤ Geometry.lo (u a) p ∧ g.hi (u a) p ≤ hi) (le : lo ≤ hi) (pos : 0 < θ) :
    len (t.sup (P.window pole p <| u ·)) (ball θ) ≤ θ * (P.unit * (D.volume * (hi - lo + 2 * θ))) := le_of_forall_pos_le_add fun ε e => by
  obtain rfl | ne := t.eq_empty_or_nonempty
  · have := P.unit_pos; have := volume_nonneg D; have := sub_nonneg.2 le; rw [len_of_le (by simp)]; positivity
  obtain ⟨E, pE, l, eq⟩ := exists_nef pole
  obtain ⟨Q, short⟩ := P.exists_quality pE (by simp [eq]) le pos (ρ := 1) (by simp) e p
  obtain ⟨S, top, within, sharp, obeys⟩ := P.exists_sharp pole pE l (by simp [eq]) (by simp [eq, deg, w0]) Q (t.finite_toSet.image u) (forall_mem_image.2 fun a i => (h a i).1)
  obtain ⟨U, h, k⟩ : ∃ U, P.Profile W E 1 Q (corner lo hi) p U ∧ (limitBoundedOperator P.pow (P.side p U)).lattice = t.sup' ne (P.window pole p <| u ·) := by
    refine Finset.sup'_induction ne _ (p := fun N => ∃ U, P.Profile W E 1 Q (corner lo hi) p U ∧ (limitBoundedOperator P.pow (P.side p U)).lattice = N)
      (by rintro _ ⟨_, a, rfl⟩ _ ⟨_, b, rfl⟩; exact a.sup b) fun a i => ?_
    obtain ⟨v, d, e, le⟩ := P.exists_multiple (R := fun i v => (op v • S i).IsBoundedByPow univ (g.core W (Q i)) fun z => pw (low z E + (s i.1).weight (u a) z.base))
      pole top (obeys _ ⟨a, i, rfl⟩)
    obtain ⟨x, y⟩ := profile within sharp pE d le p (-u a (p, false))
    exact ⟨_, x.mono fun t => by have := (h a i).2; simp only [corner, min_def]; split <;> nlinarith, by rw [y, e]; rfl⟩
  simpa [Bop.len, k, Finset.sup'_eq_sup, Divisor.volume, eq] using short U (by simpa using h)

theorem fib_inf_le {B} (thick : ∀ u, ‖u‖ ≤ B + 1 → ∀ q, g.mass u q < w) (a : ‖u‖ ≤ B) (b : ‖u'‖ ≤ B) (e : g.hi u p = Geometry.lo u' p) (mem : θ ∈ Ioc 0 1) :
    rk (fib (P.window pole p u ⊓ (P.window pole p u' ⊔ ball θ))) ≤ 0 := by
  obtain ⟨θ0, θ1⟩ := mem
  have B0 := (norm_nonneg _).trans a
  have top {u : Fin 2 × Bool → ℝ} (a : ‖u‖ ≤ B) := sub_nonneg.2 ((le_abs_self _).trans ((norm_le_pi_norm u (p, false)).trans a))
  let z : Fin 2 × Bool → ℝ := Pi.single (p, false) (B + θ)
  obtain ⟨ρ, ρ0, small⟩ := exists_rat_btwn (show 0 < θ / (|g.hi u p| + B + θ) by positivity)
  rw [lt_div_iff₀ (by positivity)] at small
  have ρ1 : (ρ : ℝ) ≤ 1 := by nlinarith [abs_nonneg (g.hi u p)]
  refine le_of_tendsto_of_tendsto (tendsto_len_div (inf_le_left.trans (P.window_le pole p u))) (((show Continuous fun δ : ℝ => P.unit * (D.volume * (2 * δ / ρ)) by
    fun_prop).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun δ pos => (div_le_iff₀' pos).2 (le_of_forall_pos_le_add fun ε ε0 => ?_))
  obtain ⟨E, pE, l, eq⟩ := exists_nef pole
  obtain ⟨Q, short⟩ := P.exists_quality pE (by simp [eq]) (le_refl (g.hi u p)) pos ⟨ρ0, ρ1⟩ ε0 p
  obtain ⟨S, all, within, sharp, obeys⟩ := P.exists_sharp pole pE l (by simp [eq]) (by simp [eq, deg, w0]) Q (toFinite {u, u', z}) fun x i => thick x (by
    rcases i with rfl | rfl | rfl <;> try linarith
    simpa [z, Pi.norm_single, abs_of_pos (add_pos_of_nonneg_of_pos B0 θ0)])
  obtain ⟨v, v', d, d', heights, heights', near, lattice⟩ := P.exists_pair pole all u u' p θ
  have := limited d; have := limited d'
  let y i := (v i * (Bop.power K (-u (p, false))).1 - v' i * (Bop.power K (-u' (p, false))).1) * (Bop.power K (-B))⁻¹.1
  have dy : ∀ᶠ i in P.𝒰, Deep 0 (y i) := by
    filter_upwards [d, d'] with i d d'
    exact (Deep.sub (t := -B) (d.mul (.power _) (by linarith [top a])) (d'.mul (.power _) (by linarith [top b]))).mul (.power_inv (-B))
  obtain ⟨x, thin, h₁, h₂, h₃⟩ := exists_thin ((obeys u (by simp) v d heights).and ((obeys u' (by simp) v' d' heights').and (obeys z (by simp) y dy fun q => by
    obtain rfl | n := eq_or_ne q (p, false)
    · refine (near.mul (deep_lim P.pow (.of_forall fun _ => .power_inv (-B))) (by simp [z, add_comm])).of_eq ?_
      rw [limitBoundedOperator_mul P.pow, limitBoundedOperator_sub P.pow, limitBoundedOperator_mul P.pow, limitBoundedOperator_mul P.pow]; simp only [mul_assoc, lim_power]
    · exact (deep_lim _ (.of_forall (P.deep_part _))).mul ((deep_lim _ (within.deep pE)).mul (deep_lim _ dy) le_rfl) (by simp [z, n]))))
  have int {v : ℕ × ℕ → Bop K} (d : ∀ᶠ i in P.𝒰, Deep 0 (v i)) : ∀ᶠ i in P.𝒰, Deep 0 (v i * x i) := d.mp (thin.deep.mono fun _ b a => a.mul b)
  obtain ⟨one, k⟩ := profile within sharp pE (int d) h₁ p (-u (p, false))
  rw [limitBoundedOperator_mul _ (limited d) (limited thin.deep), ← mul_assoc, thin.lattice_mul P.pow, lattice] at k
  refine le_trans (by rw [Bop.len, k]) ((short _ ⟨one.1, one.2, ?_⟩).trans (by simp [Divisor.volume, eq]))
  filter_upwards [one.3, (profile within sharp pE (int d') h₂ p (-u' (p, false))).1.3, (profile within sharp pE (int dy) h₃ p (-B)).1.3] with i one two three j
  have M : (0 : ℝ) < (s i.1).M := Nat.cast_pos.2 (s i.1).pos
  have sub := circleNeighbourhood_mono ((s i.1).rim (p, false) j) (mul_le_mul_of_nonneg_right ρ1 M.le)
  rw [← inter_union_sdiff {z ∈ g.core W (Q i) | _} {z | inward ((s i.1).rim (p, false) j) z.base / (s i.1).M ≤ 0}]
  refine (((one j).onto (by exact fun _ h => ⟨h.1.1, sub h.1.2⟩)).weaken fun _ h => by simp [corner, min_eq_left (mem_ofPred.1 h.2), sub_mul]).union ?_
  refine Eq.subst (motive := fun S : L.Fun => S.IsBoundedByPow _ _ _) ?_ ((((two j).onto (by exact fun _ h => ⟨h.1.1, sub h.1.2⟩)).weaken fun _ h => ?_).add
    (((three j).onto (by exact fun _ h => ⟨h.1.1, sub h.1.2⟩)).weaken fun y h => negPower_anti (add_le_add_right ?_ _)))
  · simp only [times, y, smul_smul, ← op_mul, ← add_smul, ← op_add, mul_assoc, ← (commute_power _ (x i)).eq, Units.inv_mul_cancel_left, sub_mul, add_sub_cancel]
  · simp [corner, e, min_eq_right (le_of_not_ge (mt mem_ofPred.2 h.2))]
  have t0 := le_of_not_ge (mt mem_ofPred.2 h.2); have t1 := (div_le_iff₀ M).2 (abs_le.1 (abs_inward h.1.2)).2
  generalize inward _ y.base / _ = t at t0 t1
  simp [corner, t0, z, Geometry.lo]; nlinarith [le_abs_self (g.hi u p), abs_nonneg (g.hi u p)]

end SteinbergForms.Filling.Stokes.Spiked

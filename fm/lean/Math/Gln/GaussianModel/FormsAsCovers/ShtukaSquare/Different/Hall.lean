import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Smooth.MatrixUpperBound

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal

variable {R : Type} [Sections R] {Rel : Set (ℝ × R)} {a w t T D r ε : ℝ} {e c u u' m : R}

def Space.ideal (Y : Space R) (Rel : Set (ℝ × R)) (D : ℝ) : Submodule Y.Λ Y.Amb := ⨆ p : Rel, Y.im p.1.2 (D - p.1.1)

theorem Space.ideal_le (Y : Space R) (h : ∀ p ∈ Rel, p.2 ∈ sec R p.1) (D) : Y.ideal Rel D ≤ Y.Γ D := iSup_le fun p => by simpa using Y.im_le (h p p.2) (D - p.1.1)

def Space.core (Y : Space R) (T : ℝ) (X : Submodule Y.Λ Y.Amb) : Submodule Y.Λ Y.Amb := 
  Y.ideal {p | p.2 ∈ sec R p.1 ∧ Y.im p.2 (T - p.1) ≤ X ∧ p.1 ∈ Set.range Rat.cast} T

def Space.Flat (Y : Space R) (T : ℝ) : Prop := ∀ ⦃ι : Type⦄ [Fintype ι] (s : R) (g : ι → R) (a : ι → ℝ),
  Y.G (Y.Γ T ⊓ (⨆ j, Y.im (g j) (a j)).comap (Y.act s)) (Y.core T (Y.Γ T ⊓ (⨆ j, Y.im (g j) (a j)).comap (Y.act s))) = 0

theorem Space.core_times (Y : Space R) {s : R} {X X'} (m : s ∈ sec R 0) (l : Y.times s X ≤ X') (h : Y.G X (Y.core T X) = 0) : Y.G (Y.times s X) (Y.core T X') = 0 :=
  Y.G.zero_trans (nonpos_iff_eq_zero.1 ((Y.G.map_le (Y.act s) ..).trans h.le)) <| Y.G.eq_zero <| (Y.times_iSup ..).trans_le <| iSup_le fun p =>
    le_iSup_of_le ⟨(p.1.1, s * p.1.2), by simpa using mul_mem_sec m p.2.1, (Y.times_mul ..).trans_le ((Y.times_mono p.2.2.1).trans l), p.2.2.2⟩ (Y.times_mul ..).ge

theorem Space.Flat.ideal {Y : Space R} (h : Y.Flat T) (rel : ∀ p ∈ Rel, p.2 ∈ sec R p.1) (s D) :
    Y.G (Y.Γ T ⊓ (Y.ideal Rel D).comap (Y.act s)) (Y.core T (Y.Γ T ⊓ (Y.ideal Rel D).comap (Y.act s))) = 0 := by
  refine nonpos_iff_eq_zero.1 (le_of_forall_gt_imp_ge_of_dense fun ε p => ?_)
  obtain ⟨S, near⟩ := exists_finset_near Y.G (A := fun p : Rel => Y.im p.1.2 (D - p.1.1)) (c := ε) (Y.ne_top (Y.ideal_le rel D)) (by simpa [Space.ideal])
  have := Y.core_times (X' := Y.Γ T ⊓ (Y.ideal Rel D).comap (Y.act s)) (const_mem (one_mem _))
    ((Y.times_one _).trans_le (inf_le_inf_left _ (comap_mono (iSup_comp_le (fun p : Rel => Y.im p.1.2 (D - p.1.1)) _)))) (h s (fun p : S => p.1.1.2) (D - ·.1.1.1))
  rw [Y.times_one] at this
  exact (Y.G.triangle ..).trans ((add_le_add (Y.G.inf_inf ..) this.le).trans (by simpa using (Y.G.comap_le ..).trans near.le))

structure Geometry.Loose (Y : Geometry R) : Prop where
  lim_le {ι : Type} [Fintype ι] {x : ℕ → R} {y : ι → ℕ → R} {t r : ℝ} {t' : ι → ℝ} : 0 ≤ r →
    (∀ ε > 0, ∀ᶠ n in atTop, Y.G (Y.im (x n) t) (⨆ j, Y.im (y j n) (t' j)) ≤ .ofReal (r + ε)) → ∀ᶠ L in Y.limits, Y.G (Y.im (L x) t) (⨆ j, Y.im (L (y j)) (t' j)) ≤ .ofReal r
  lim_mem {x : ℕ → R} {a : ℝ} : (∀ t > 0, ∀ ε > 0, ∀ᶠ n in atTop, Y.G (Y.im (x n) t) (Y.Γ (a + t)) ≤ .ofReal ε) → ∀ᶠ L in Y.limits, L x ∈ sec R a

namespace Geometry
variable {Y : Geometry R}

theorem Loose.lim_ideal (h : Y.Loose) (rel : ∀ p ∈ Rel, p.2 ∈ sec R p.1) {x y : ℕ → R} (pos : 0 ≤ r)
    (l : ∀ ε > 0, ∀ᶠ n in atTop, Y.G (Y.im (x n) t) (Y.im (y n) T ⊔ Y.ideal Rel D) ≤ .ofReal (r + ε)) :
    ∀ᶠ L in Y.limits, Y.G (Y.im (L x) t) (Y.im (L y) T ⊔ Y.ideal Rel D) ≤ .ofReal r := by
  suffices ∀ η > 0, ∀ᶠ L in Y.limits, Y.G (Y.im (L x) t) (Y.im (L y) T ⊔ Y.ideal Rel D) ≤ .ofReal (r + η) from
    (eventually_countable_forall.2 fun k : ℕ => this _ (Nat.one_div_pos_of_nat (n := k))).mono fun L =>
      ge_of_tendsto' (x := atTop) (ENNReal.tendsto_ofReal (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_add r))
  intro η p
  obtain ⟨S, near⟩ := exists_finset_near Y.G (A := fun p : Rel => Y.im p.1.2 (D - p.1.1)) (c := .ofReal η) (Y.ne_top (Y.ideal_le rel D)) (by simpa [Space.ideal])
  have := h.lim_le (ι := Option S) (x := x) (t := t) (y := (·.elim y fun p _ => p.1.1.2)) (t' := (·.elim T (D - ·.1.1.1))) (r := r + η) (by positivity)
    fun ε q => (l ε q).mono fun n l => by
      rw [iSup_option, add_right_comm, ENNReal.ofReal_add (by positivity) p.le]
      exact (Y.G.triangle ..).trans (add_le_add l ((Y.G.sup_sup ..).trans (by simpa using near.le)))
  filter_upwards [this, eventually_all.2 fun p : S => Y.lim_const p.1.1.2] with L l e
  simp only [iSup_option, Option.elim, e] at l
  exact (Y.G.anti_right (sup_le_sup_left (iSup_comp_le (fun p : Rel => Y.im p.1.2 (D - p.1.1)) _) _)).trans l

variable (Y) in
structure IsBest (Rel : Set (ℝ × R)) (𝔤 : AddSubgroup R) (e : R) (w T : ℝ) (u : R) : Prop where
  mem : u ∈ 𝔤
  source : u * e = u
  best {v : R} : v ∈ 𝔤 → v * e = v → Y.G (Y.im v T ⊔ Y.ideal Rel (w + T)) ⊥ ≤ Y.G (Y.im u T ⊔ Y.ideal Rel (w + T)) ⊥

variable {𝔤 : AddSubgroup R} (N : Y.IsColumns w 𝔤) (rel : ∀ p ∈ Rel, p.2 ∈ sec R p.1)
include N rel

theorem exists_isBest (loose : Y.Loose) (e T) : ∃ u, Y.IsBest Rel 𝔤 e w T u := by
  have le {u} (m : u ∈ 𝔤) := sup_le (Y.im_le (N.le m) T) (Y.ideal_le rel _)
  let ℓ (u : {u // u ∈ 𝔤 ∧ u * e = u}) := (Y.G (Y.Γ (w + T)) (Y.im u T ⊔ Y.ideal Rel (w + T))).toReal
  have bdd : BddBelow (Set.range ℓ) := ⟨0, Set.forall_mem_range.2 fun _ => ENNReal.toReal_nonneg⟩
  obtain ⟨y, -, lim, h⟩ := exists_seq_tendsto_sInf (S := .range ℓ) ⟨_, ⟨0, by simp⟩, rfl⟩ bdd
  choose x h using h
  obtain rfl := funext h
  have pos := ge_of_tendsto' lim fun _ => ENNReal.toReal_nonneg
  obtain ⟨L, l, m, a, b⟩ := ((loose.lim_ideal rel (x := fun _ => 1) (y := (x ·)) (t := w + T) (T := T) (D := w + T) pos fun ε p =>
    (lim.eventually_le_const (lt_add_of_pos_right _ p)).mono fun n l => by
      rwa [Space.im, Y.times_one, ENNReal.le_ofReal_iff_toReal_le (Y.ne_top le_rfl) (by positivity)]).and <| (N.closed fun n => (x n).2.1).and <|
    (Y.lim_mul (x ·) fun _ => e).and ((Y.lim_const e).and (Y.lim_const 1))).exists
  refine ⟨_, m, by simpa [b.1, Pi.mul_def, (x _).2.2] using a.symm, fun {v} h k => (ENNReal.toReal_le_toReal (Y.ne_top (le h)) (Y.ne_top (le m))).1 ?_⟩
  rw [b.2, Space.im, Y.times_one] at l
  have := (ENNReal.toReal_le_of_le_ofReal pos l).trans (csInf_le bdd ⟨⟨v, h, k⟩, rfl⟩)
  simp only [ℓ, Y.len_quot (le m), Y.len_quot (le h)] at this
  exact (sub_le_sub_iff_left _).1 this

variable (count : Rel.Countable)
include count

theorem IsBest.block (h : Y.IsBest Rel 𝔤 e w T u) (h' : Y.IsBest Rel 𝔤 e w T u') (x : m ∈ 𝔤) (y : m * e = m) {F : Set R} (c : F.Countable) :
    Y.G (Y.times m (Y.Γ T ⊓ (Y.ideal Rel (w + T)).comap (Y.act u'))) (Y.im u T ⊔ Y.ideal Rel (w + T)) = 0 ∧
      ∃ E U, IsPair E ∧ (∀ s ∈ F, Passes E s) ∧ Y.Kept E (Y.ideal Rel (w + T)) ∧ Y.IsBest Rel 𝔤 e w T U ∧
        ∀ k, U * E 0 k = E 0 k * u ∧ U * E 1 k = E 1 k * u' + E 0 k * m := by
  obtain ⟨E, pair, p⟩ := exists_pair ((((c.union (count.image Prod.snd)).insert u).insert u').insert m)
  simp only [Set.forall_mem_insert] at p
  obtain ⟨pm, pu', pu, p⟩ := p
  have kept : Y.Kept E (Y.ideal Rel (w + T)) := .iSup fun q => (Y.kept_Γ pair _).times (p _ (.inr ⟨q, q.2, rfl⟩))
  have mem : E 0 0 * u + E 1 1 * u' + E 0 1 * m ∈ 𝔤 := by
    rw [← pu, ← pu', ← pm]; exact add_mem (add_mem (N.mul h.mem (pair.const ..)) (N.mul h'.mem (pair.const ..))) (N.mul x (pair.const ..))
  have source : (E 0 0 * u + E 1 1 * u' + E 0 1 * m) * e = E 0 0 * u + E 1 1 * u' + E 0 1 * m := by simp only [add_mul, mul_assoc, h.source, h'.source, y]
  have right (k) : (E 0 0 * u + E 1 1 * u' + E 0 1 * m) * E 0 k = E 0 k * u ∧ (E 0 0 * u + E 1 1 * u' + E 0 1 * m) * E 1 k = E 1 k * u' + E 0 k * m := by
    simp [add_mul, mul_assoc, pu _ _, pu' _ _, pm _ _, pair.mul']
  have left : E 1 1 * (E 0 0 * u + E 1 1 * u' + E 0 1 * m) = E 1 1 * u' := by simp [mul_add, pair.mul']
  generalize E 0 0 * u + E 1 1 * u' + E 0 1 * m = U at mem source right left
  have best := h.best mem source; have same := h'.best h.mem h.source
  have fin : Y.G (Y.im u T ⊔ Y.ideal Rel (w + T)) ⊥ ≠ ∞ := Y.ne_top (sup_le (Y.im_le (N.le h.mem) T) (Y.ideal_le rel _))
  have key := Y.triangular pair (W := Y.im U T ⊔ Y.ideal Rel (w + T))
    ((((Y.kept_Γ pair T).times pu).sup kept).sup (((Y.kept_Γ pair T).inf (kept.comap pu')).times pm)) (((Y.kept_Γ pair T).times pu').sup kept)
    (by
      simp only [Space.times_sup, ← Space.times_mul, sup_le_iff]
      refine ⟨⟨le_sup_of_le_left ((right 0).1 ▸ Y.im_mul_const_le _ (pair.const ..) _), le_sup_of_le_right (kept ..)⟩, Y.times_le.2 fun ξ k => ?_⟩
      rw [eq_sub_of_add_eq' (right 0).2.symm, sub_smul, mul_smul, mul_smul]
      exact sub_mem_sup ⟨_, Y.const_smul_mem (pair.const ..) k.1, rfl⟩ (Y.times_le.1 (kept ..) _ k.2))
    (by simp only [Space.times_sup, ← Space.times_mul, left, le_rfl])
  grw [← same, Y.G.sup_left (Y.im u T ⊔ _), sup_bot_eq, add_right_comm, ← two_mul] at key
  refine ⟨nonpos_iff_eq_zero.1 (ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top (by simp) fin) (key.trans (by grw [best, add_zero]))), E, U, pair,
    fun s k => p s (.inl k), kept, ⟨mem, source, fun a b => (h.best a b).trans ((ENNReal.mul_le_mul_iff_right two_ne_zero (by simp)).1 (le_self_add.trans key))⟩, right⟩

theorem exists_generating (loose : Y.Loose) (flat : Y.Flat T) (mul : ∀ m ∈ 𝔤, ∀ s ∈ sec R 0, m * s ∈ 𝔤) (const : e ∈ consts R) (idem : e * e = e) (lt : r < ‖e‖)
    (bound : ∀ X ≤ Y.Γ T, (∀ s ∈ sec R 0, Y.times s X ≤ X) → Y.G X (Y.core T X) = 0 →
      (Y.G (⨆ m ∈ 𝔤, Y.im m T) (Y.ideal Rel (w + T) ⊔ ⨆ m ∈ 𝔤, Y.times m X)).toReal ≤ r * (Y.G (Y.Γ T) X).toReal) :
    ∃ u ∈ 𝔤, u * e = u ∧ ∀ m ∈ 𝔤, Y.G (Y.im m T) (Y.im u T ⊔ Y.ideal Rel (w + T)) = 0 := by
  obtain ⟨u, h⟩ := exists_isBest N rel loose e T
  let X := ⨆ (v) (_ : Y.IsBest Rel 𝔤 e w T v) (s ∈ sec R 0), Y.times (s * e) (Y.Γ T ⊓ (Y.ideal Rel (w + T)).comap (Y.act v))
  have times_le {s W} : Y.times s X ≤ W ↔ ∀ v, Y.IsBest Rel 𝔤 e w T v → ∀ s' ∈ sec R 0, Y.times (s * s' * e) (Y.Γ T ⊓ (Y.ideal Rel (w + T)).comap (Y.act v)) ≤ W := by
    simp only [X, Space.times_iSup, iSup_le_iff, Space.times_mul]
  have mem := (times_le (s := 1) (W := X)).1 (by simp)
  simp only [one_mul] at mem
  have le : X ≤ Y.Γ T := iSup₂_le fun _ _ => iSup₂_le fun s k => by simpa using (Y.times_mono inf_le_left).trans (Y.im_le (mul_const_mem k const) T)
  have stable (s) (k : s ∈ sec R 0) : Y.times s X ≤ X := times_le.2 fun v b s' k' => mem v b _ (by simpa using mul_mem_sec k k')
  have keep {c ξ} (k : c ∈ consts R) : ξ ∈ X → c • ξ ∈ X := Y.times_le.1 (stable c (const_mem k)) ξ
  let P (η : Y.Amb) := ∃ F : Set R, F.Countable ∧ ∀ c ∈ consts R, (∀ s ∈ F, Commute s c) → ∀ v, Y.IsBest Rel 𝔤 e w T v → ∀ ξ ∈ Y.Γ T,
    v • ξ - c • η ∈ Y.ideal Rel (w + T) → e • ξ ∈ X
  have step {v m ζ η} (b : Y.IsBest Rel 𝔤 e w T v) (x : m ∈ 𝔤) (y : m * e = m) (z : ζ ∈ Y.Γ T ⊓ (Y.ideal Rel (w + T)).comap (Y.act v)) : P η → P (m • ζ + η) := by
    refine fun ⟨F, cF, p⟩ => ⟨insert m F, cF.insert m, fun c k comm u b' ξ i j => ?_⟩
    obtain ⟨E, U, pair, pass, kept, best, eq⟩ := (b'.block N rel count b (m := c * m) ((comm m (.inl rfl)).eq ▸ N.mul x k) (by rw [mul_assoc, y]) (cF.insert e)).2
    rw [← one_smul R (e • ξ), ← pair.sum, Finset.sum_smul]
    refine sum_mem fun l _ => ?_
    convert keep (pair.const l 0) (p (E 0 l * c) (mul_mem (pair.const ..) k) (fun s f => .mul_right (pass s (.inr f) 0 l) (comm s (.inr f))) U best (E 0 l • ξ - E 1 l • ζ)
      (sub_mem (Y.const_smul_mem (pair.const ..) i) (Y.const_smul_mem (pair.const ..) z.1)) _) using 1
    · simp [smul_sub, ← mul_smul, pass e (.inl rfl) _ _, pair.mul']
    · convert sub_mem (Y.times_le.1 (kept 0 l) _ j) (Y.times_le.1 (kept 1 l) (v • ζ) z.2) using 1
      simp only [smul_sub, smul_add, ← mul_smul, (eq l).1, (eq l).2, add_smul]; abel
  let W : Submodule Y.Λ Y.Amb := {
    carrier := {ζ | ∀ (a : Y.Λ) η, P η → P (a • ζ + η)}
    zero_mem' := fun _ _ p => by rwa [smul_zero, zero_add]
    add_mem' := fun x y a η p => by rw [smul_add, add_assoc]; exact x a _ (y a η p)
    smul_mem' := fun b _ x a η p => by rw [← mul_smul]; exact x _ η p }
  have all : ⨆ m ∈ 𝔤, Y.times m X ≤ W := iSup₂_le fun m k => times_le.2 fun v b s i => Y.times_le.2 fun ζ z a η p => by
    rw [← smul_comm]; exact step b (N.mul (mul m k s i) const) (by rw [mul_assoc, idem]) (Submodule.smul_mem _ a z) p
  have inj : Y.im e T ⊓ (Y.ideal Rel (w + T) ⊔ ⨆ m ∈ 𝔤, Y.times m X).comap (Y.act u) ≤ Y.times e X := by
    rintro _ ⟨⟨ξ, i, rfl⟩, k⟩
    obtain ⟨j, a, η, b, eq : j + η = u • e • ξ⟩ := mem_sup.1 k
    obtain ⟨F, -, p⟩ := all b 1 0 ⟨∅, by simp, fun c _ _ v b ξ i j => by simpa using Y.times_le.1 (mem v b 1 (const_mem (one_mem _))) ξ ⟨i, by simpa using j⟩⟩
    rw [← mul_smul, h.source] at eq
    exact ⟨_, p 1 (one_mem _) (by simp) u h ξ i (by simpa [← eq]), by simp [← mul_smul, idem]⟩
  have zero : Y.G (Y.Γ T) X = 0 := by
    have a : (Y.G (Y.im e T) (Y.times e X)).toReal = ‖e‖ * _ :=
      Y.len_const_mod (Const.incl R).toRingHom (.mk e const) le le_rfl (fun c _ => keep c.mem) fun c _ => Y.const_smul_mem c.mem
    have b := Y.G.anti_right (X := Y.im e T) inj
    rw [Y.G.self_inf, ← Y.G.map_left, ← Space.times, ← Y.times_mul, h.source] at b
    replace b := (ENNReal.toReal_mono (Y.ne_top (iSup₂_le fun m k => Y.im_le (N.le k) T)) (b.trans (Y.G.mono_left (le_iSup₂ (f := fun m _ => Y.im m T) u h.mem)))).trans
      (bound X le stable <| Y.G.le_closure_iff.1 <| iSup₂_le fun v b => iSup₂_le fun s k =>
        Y.G.le_closure_iff.2 (Y.core_times (mul_const_mem k const) (mem v b s k) (flat.ideal rel ..)))
    exact ((ENNReal.toReal_eq_zero_iff _).1 (le_antisymm (by nlinarith) ENNReal.toReal_nonneg)).resolve_right (Y.ne_top le_rfl)
  refine ⟨u, h.mem, h.source, fun m k => Y.G.zero_trans (nonpos_iff_eq_zero.1 ((Y.G.map_le (Y.act m) ..).trans zero.le)) (Y.G.le_closure_iff.1 (times_le.2 fun v b s i => ?_))⟩
  exact Y.G.le_closure_iff.2 (h.block N rel count b (N.mul (mul m k s i) const) (by rw [mul_assoc, idem]) Set.countable_empty).1

end Geometry
end FormsAsCovers.Blur

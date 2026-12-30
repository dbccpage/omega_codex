import Gln.GaussianModel.RankTwo.Leaf.ColumnBlocks.Frames.LatticeAsSystem

noncomputable section
namespace RankTwoForms.Leaf.Near
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub ValuedField

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {w : Weight P} {A : P → K.Sub Unit} {M J Y : K.Mod Unit} {N : K.Sub Unit}
  {X X' T T' : Samp K P} {U : Set P} {s s' r r' θ η ε ε' Λ L : ℝ}

structure Sinks (w : Weight P) (U : Set P) (A : P → K.Sub Unit) (M J : K.Mod Unit) (s ε : ℝ) : Prop where
  le : J ≤ M
  ge : twist s M ≤ J
  near : gap (w.restrict U) A J (twist s M) + gap (w.restrict Uᶜ) A M J ≤ ε

namespace Sinks

theorem empty (p : 0 ≤ s) : Sinks w ∅ A M M s 0 := ⟨le_rfl, twist_le _ p, by rw [gap_self]; simp [gap]⟩

theorem zero : Sinks w U A M M 0 0 := by constructor <;> simp

theorem inside (h : Sinks w U A M J s ε) : gap (w.restrict U) A J (twist s M) ≤ ε := by
  obtain ⟨_, _, h⟩ := h; linarith [gap_nonneg (w.restrict Uᶜ) A M J]

theorem shrink [w.IsMean] (h : Sinks w U X.kernel (lat X.source) J s ε) (rank : X.HasRank w r) (hi : Y ≤ J) (lo : twist θ J ≤ Y) (p : 0 ≤ θ) :
    Sinks w U X.kernel (lat X.source) Y (s + θ) (ε + θ * r) := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨hi.trans a, by grw [add_comm, ← twist_twist, b, lo], ?_⟩
  grw [gap_triangle _ _ Y (twist s (lat X.source)) (twist (s + θ) (lat X.source)), gap_mono hi (le_refl (twist s (lat X.source))), ← twist_twist,
    gap_twist s (lat X.source) (twist θ (lat X.source)), gap_mono (le_refl (lat X.source)) lo,
    gap_triangle _ _ (lat X.source) (twist θ (lat X.source)) (twist θ J), gap_twist θ (lat X.source) J, gap_twist_self (rank.restrict _) p,
    gap_twist_self (rank.restrict _) p]
  simp [w.prob_compl]; linarith

theorem pair (h : Sinks w U A M J s ε) (k : Sinks w Uᶜ A M Y s' ε') : Sinks w Uᶜ A J (twist s Y) (s + s') (ε + ε') := by
  obtain ⟨⟨a, b, c⟩, a', b', c'⟩ := And.intro h k
  refine ⟨by grw [a', b], by grw [← twist_twist, a, b'], ?_⟩
  rw [compl_compl] at c' ⊢
  grw [← twist_twist, gap_twist s Y (twist s' J), gap_triangle _ A Y (twist s' M) (twist s' J), gap_twist s' M J,
    gap_triangle (w.restrict U) A J (twist s M) (twist s Y), gap_twist s M Y]
  linarith

theorem form (h : Sinks w U A M J s ε) (f : Form A M T) : ∃ Y, Sinks w U T.kernel (lat T.source) Y s ε := by
  obtain ⟨⟨hi, lo, h⟩, _, v, -, E, b, rfl⟩ := And.intro h f
  obtain ⟨g, e, e'⟩ := Samp.exists_perm E fun z => b.rel.relPreimage (A z)
  simp only [e, e', inf_of_le_right (b.relPreimage_le _), ← move_lat, ← b.down_self]
  refine ⟨move g (b.down J), by gcongr, by rw [← move_twist, ← b.down_twist]; gcongr, ?_⟩
  rwa [← move_twist, ← b.down_twist, gap_move, gap_move, gap_down b v hi, gap_down b v le_rfl]

theorem hasSection [w.IsMean] (h : Sinks w Uᶜ T.kernel (lat T.source) Y s ε) (o : T.HasMeanExchangeableKernel w) (rank : ∀ z, T.rank z = r) (p : 0 ≤ s) (q : 0 ≤ η)
    (l : ε < η * r) : HasSection w T U s η := by
  obtain ⟨hi, lo, h⟩ := h
  obtain ⟨_, i, -, v, -, E, b, rfl⟩ := exists_form T hi lo
  obtain ⟨S, c, n, a⟩ := exists_common_sites E fun z => b.rel.relPreimage (T.kernel z)
  have mean : w T.rank = r := by simp [funext rank]
  have r0 : 0 ≤ r := mean ▸ w.nonneg T.rank_nonneg
  have := o.out; have := sub_pos.2 l
  have : w.IsMeanExchangeable fun z => b.rel.relPreimage (T.kernel z) := Weight.IsMeanExchangeable.map _
  obtain ⟨G, g, -, e, k⟩ := Heights.exists_section w E _ (ε := (η * r - ε) / (s + 1)) c Set.countable_empty (by simp) n a (r := r)
    (fun z => by simp [← rank z, i.rank_eq]) r0 (by simpa [i.size_eq, mean] using w.le_const T.rank_le_size) (by positivity)
  have y : b.up (lat G) ≤ Y := by grw [g, b.up_lat]
  refine ⟨_, y.trans hi, ?_, ?_⟩
  · have := b.rk_relPreimage (span (b.up (lat G)))
    rw [← b.span_down, b.down_up, inf_of_le_left (span.mono y), core_eq_bot v, excess_bot₂] at this
    rw [← this, mean]; simp [inf_of_le_left g, e]; nlinarith
  have k : gap w T.kernel Y (b.up (lat G) ⊔ twist s Y) ≤ η * r - ε := by
    rw [← gap_down b v le_rfl]
    refine le_trans (le_of_eq ?_) ((k s p).trans (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; linarith))
    simp [gap, vanish, sup_assoc, inf_of_le_left ((lat_le_sub _).trans (sub.mono g))]
  have deep : twist s (lat T.source) ≤ ball s := by simp [twist_lat]
  change gap _ _ _ _ + gap _ _ _ _ ≤ _
  rw [compl_compl] at h
  have := w.restrict_le U _ (bdd_len T.kernel Y (b.up (lat G) ⊔ twist s Y)) fun _ => len_nonneg ..
  grw [gap_triangle _ T.kernel (lat T.source) Y (b.up (lat G) ⊔ ball s), gap_mono (w := w.restrict Uᶜ) y deep,
    gap_mono (le_refl Y) (sup_le_sup_left (((twist s).mono hi).trans deep) (b.up (lat G))), mean]
  change gap _ _ _ _ ≤ gap _ _ _ _ at this; linarith

end Sinks

def IsSublatticeOfExponent (w : Weight P) (X T : Samp K P) (r s ε : ℝ) : Prop := (∀ z, X.rank z = r) ∧ ∃ J, Form X.kernel J T ∧ J ≤ lat X.source ∧
  twist s (lat X.source) ≤ J ∧ gap w X.kernel J (twist s (lat X.source)) ≤ ε * r

theorem lenHull_sub_mono {B : P → K.Mod Unit} (i : Y ≤ M) (p : 0 ≤ Λ) (l : Λ ≤ L) (u : M ≲ᵤ B) :
    w.lenHull L Y B + w.lenHull Λ M B ≤ w.lenHull Λ Y B + w.lenHull L M B := by
  have := p.trans l
  obtain ⟨⟨Z, ⟨z, _, e⟩, -⟩, R, ⟨r, _, e'⟩, -⟩ := And.intro (w.exists_isLenMinimiser Λ Y B) (w.exists_isLenMinimiser L M B)
  have a := w.lenHull_le L B (inf_le_left.trans z : Z ⊓ R ≤ Y)
  have b := w.lenHull_le Λ B (sup_le (z.trans i) r)
  have c : len Y (Z ⊓ R) + len M (Z ⊔ R) = len Y Z + len M R := by
    rw [← len_add (inf_le_left (b := R)) z (by within), ← len_add (le_sup_right (a := Z)) (sup_le (z.trans i) r) (by within), len_inf, len_sup]; ring
  nlinarith [w.lenShare_submodular B Z R, w.lenShare_mono (B := B) (fun _ => le_rfl) (inf_le_right : Z ⊓ R ≤ R)]

namespace IsSublatticeOfExponent

theorem refl (h : ∀ z, X.rank z = r) : IsSublatticeOfExponent w X X r 0 0 := ⟨h, _, form_self X, le_rfl, by simp, by simp⟩

theorem mul (h : IsSublatticeOfExponent w X T r s ε) (k : IsSublatticeOfExponent w X' T' r' s' ε') (p : 0 ≤ r) (q : 0 ≤ r') : IsSublatticeOfExponent w (X * X') (T * T') (r * r') (s + s') (ε + ε') := by
  obtain ⟨⟨x, J, f, hi, lo, h⟩, x', J', f', hi', lo', h'⟩ := And.intro h k
  refine ⟨by simp [x, x'], ?_⟩
  obtain ⟨g, S, j, a, j', a', f⟩ := f.mul f'
  replace hi' := (move g).mono hi'; replace lo' := (move g).mono lo'
  replace x' (z) : exc (perm g X'.source) (perm g (X'.kernel z)) = r' := by simpa using! x' z
  rw [← gap_move g] at h'
  simp only [move_twist, move_lat] at hi' lo' h'
  have e := span_eq hi lo; have e' := span_eq hi' lo'
  have n : On S X.source := e ▸ by sites
  have n' : On Sᶜ (perm g X'.source) := e' ▸ by sites
  rw [show X * X' = _ by simpa using sampledSystem_mul n a n' a']
  generalize move g J' = J' at *; generalize perm g X'.source = N at *
  obtain ⟨u, e₁, e₂⟩ := Samp.exists_perm (X.source ⊓ N) fun z => X.kernel z ⊔ perm g (X'.kernel z)
  rw [span_mul, e, e'] at f
  have m : lat X.source * lat N = lat (X.source ⊓ N) := lat_mul_lat
  have t : twist s (lat X.source) * twist s' (lat N) = twist (s + s') (lat (X.source ⊓ N)) := by rw [twist_mul, mul_twist, twist_twist, m]
  have le : J * J' ≤ lat (X.source ⊓ N) := m ▸ mul_le_mul_of_apart hi hi'
  simp only [e₁, e₂, ← move_lat, ← move_twist]
  refine ⟨_, f.copy u, (move u).mono le, (move u).mono (t ▸ mul_le_mul_of_apart lo lo'), ?_⟩
  have := bdd_len X.kernel J (twist s (lat X.source)); have := bdd_len (fun z => perm g (X'.kernel z)) J' (twist s' (lat N))
  rw [gap_move]
  refine (w.mono (g := fun z => r' * len J (twist s (lat X.source) ⊔ sub (X.kernel z)) + r * len J' (twist s' (lat N) ⊔ sub (perm g (X'.kernel z))))
    (fun z => ?_) (bdd_len _ _ _)).trans (by rw [w.map_add]; simp only [Weight.const_mul]; unfold gap at h h'; nlinarith)
  rw [← len_inf, ← vanish_apply _ (fun z => _ ⊓ (X.kernel z ⊔ perm g (X'.kernel z))) (fun _ => s + s') z,
    inf_vanish (le.trans (lat_le_sub _)) (lat_le_sub _), len_inf, vanish, ← t]
  have _ : J * J' ≲ twist s (lat X.source) * J' := by rw [twist_mul]; have := mul_le_mul_of_apart hi (le_refl J'); within
  have _ : twist s (lat X.source) * J' ≲ twist s (lat X.source) * twist s' (lat N) := by
    rw [mul_twist]; have := mul_le_mul_of_apart (le_refl (twist s (lat X.source))) hi'; within
  grw [len_triangle (J * J') (twist s (lat X.source) * J' ⊔ sub (X.kernel z ⊔ perm g (X'.kernel z)))
    (twist s (lat X.source) * twist s' (lat N) ⊔ sub (X.kernel z ⊔ perm g (X'.kernel z))), len_sup_of_le le_sup_right,
    Congruence.len_mul_values (T := Sᶜ) (by sites) (by sites) j' (by sites) (a' z) (by within) (by within), mul_comm J, mul_comm _ J', sup_comm (X.kernel z),
    Congruence.len_mul_values j' (a' z) j (by sites) (a z) (by within) (by within), e', x', span_twist, span_lat, ← x z]
  rfl

theorem pow (h : IsSublatticeOfExponent w X T r s ε) (p : 0 ≤ r) (n : ℕ) : IsSublatticeOfExponent w (X ^ n) (T ^ n) (r ^ n) (n * s) (n * ε) := by
  induction n with
  | zero => simpa using refl (by simp)
  | succ n k => simpa [pow_succ, add_mul] using k.mul h (by positivity) p

theorem hullAt_le_mul (h : IsSublatticeOfExponent w X T r s ε) (p : 0 ≤ s) (t : 0 < θ) (l : 0 ≤ Λ) : T.hullAt w θ Λ ≤ (s + θ) / θ * X.hullAt w (s + θ) Λ := by
  obtain ⟨-, J, f, hi, lo, -⟩ := h
  rw [f.hullAt, div_mul_eq_mul_div, Samp.hullAt, w.mul_hullAt (s + θ), Weight.hullAt]
  exact div_le_div_of_nonneg_right (w.lenHull_mono le_rfl hi fun _ => sup_le_sup_right (by grw [add_comm, ← twist_twist, lo]) _) t.le

theorem hullAt_le (h : IsSublatticeOfExponent w X T r s ε) (k : IsSublatticeOfExponent w X T' r s ε) (t : 0 < θ) (p : 0 ≤ Λ) (l : Λ ≤ L) (e : 0 ≤ ε * r) :
    T.hullAt w θ L + T'.hullAt w θ Λ ≤ T.hullAt w θ Λ + X.hull w L + 2 * L * (ε * r) / θ := by
  obtain ⟨⟨-, Y, f, hi, lo, h⟩, -, J, f', hi', lo', h'⟩ := And.intro h k
  have q := p.trans l
  have key {Y J} (hi : Y ≤ lat X.source) (lo : twist s (lat X.source) ≤ Y) (j : J ≤ lat X.source) (h : gap w X.kernel J (twist s (lat X.source)) ≤ ε * r)
      {Λ} (p : 0 ≤ Λ) : θ * w.hullAt θ Λ Y X.kernel ≤ w.lenHull Λ Y (vanish (J ⊔ Y) X.kernel fun _ => θ) + Λ * (ε * r) := by
    refine (w.mul_hullAt θ Λ Y _).trans_le (w.lenHull_le_lenHull_add fun Z z _ => ?_)
    change _ * gap _ _ _ _ ≤ _ * gap _ _ _ _ + _
    grw [gap_triangle w _ Z (twist θ (J ⊔ Y)) (twist θ Y), gap_twist θ (J ⊔ Y) Y, gap_sup_of_le le_rfl, gap_mono (le_refl J) lo, h, mul_add]
  have a := key hi lo hi' h' q; have b := key hi' lo' hi h p
  rw [sup_comm] at b
  have c := lenHull_sub_mono (w := w) (B := vanish (J ⊔ Y) X.kernel fun _ => θ) (le_sup_right : Y ≤ J ⊔ Y) p l (by within_all)
  have d := w.lenHull_mono (le_refl Λ) (le_sup_left : J ≤ J ⊔ Y) fun z => le_refl (vanish (J ⊔ Y) X.kernel (fun _ => θ) z)
  have d' := w.lenHull_mono (le_refl Λ) (le_refl Y) (B := vanish (J ⊔ Y) X.kernel fun _ => θ) (C := vanish Y X.kernel fun _ => θ) fun z => by
    gcongr; exact le_sup_right
  grw [← w.mul_hullAt θ L (J ⊔ Y), w.hullAt_le_hull θ L (J ⊔ Y), span_eq (sup_le hi' hi) (le_sup_of_le_right lo)] at c
  rw [← w.mul_hullAt θ Λ Y] at d'
  rw [f.hullAt, f.hullAt, f'.hullAt, ← sub_le_iff_le_add', le_div_iff₀ t, Samp.hull]; nlinarith

end IsSublatticeOfExponent
end RankTwoForms.Leaf.Near

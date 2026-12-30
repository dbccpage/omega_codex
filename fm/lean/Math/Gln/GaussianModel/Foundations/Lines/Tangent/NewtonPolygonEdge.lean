import Gln.GaussianModel.Foundations.Lines.Product.Main
import Gln.GaussianModel.Foundations.Lines.Tangent.Geometry
import Gln.GaussianModel.Foundations.Lines.Tangent.Substitution

namespace GaussianFoundations.Lines.Tangent.Curve
open Filter Topology Metric ENNReal
variable {N L : Type} [CompleteLattice L] [Legs (N × Fin 8) L] {r r' : N} {A : Line L r} {B : Line L r'} (C : Curve A B) {ε : ℝ}

theorem nonneg : C.terms ⊆ .Ici 0 := fun _ h => Graded.terms_nonneg _ _ _ h

theorem not_le_steps {a : ℕ → A.Point} (ha : a.Injective) {Y : L} {k w u} (ne : Y ≠ ⊥) (l : Y ≤ (A.tripod k).deg w) (hu : 0 < u) :
    ¬∀ j, Y ≤ (a j).step k u := fun h => by
  obtain ⟨n, hn⟩ := exists_lt_nsmul hu w
  exact hn.not_ge (by simpa using Line.sum_orders_le k (.range n) a (fun _ => u) ha.injOn ne l fun j _ => h j)

theorem axis_fst : ∃ β ∈ C.terms, β.1 = 0 := by
  by_contra! h
  obtain ⟨u, hu, h⟩ := C.isCompact.exists_forall_le' continuousOn_fst (a := 0) fun β m => (C.nonneg m).1.lt_of_ne' (h β m)
  obtain ⟨l₁, l₂⟩ := le_inf_iff.1 C.le_deg
  exact not_le_steps C.injective_a C.ne_bot l₁ hu fun j => le_of_disjoint (r', 1) (((C.b j).graded 1).isCompl C.w).disjoint l₂
    ((C.general (le_sup_of_le_left ((Graded.terms_x ..).2 h)) j).trans (sup_comm ..).le)

theorem axis_snd : ∃ β ∈ C.terms, β.2 = 0 := by
  by_contra! h
  obtain ⟨u, hu, h⟩ := C.isCompact.exists_forall_le' continuousOn_snd (a := 0) fun β m => (C.nonneg m).2.lt_of_ne' (h β m)
  obtain ⟨l₁, l₂⟩ := le_inf_iff.1 C.le_deg
  exact not_le_steps C.injective_b C.ne_bot l₂ hu fun j => le_of_disjoint (r, 0) (((C.a j).graded 0).isCompl C.w).disjoint l₁
    (C.general (le_sup_of_le_right ((Graded.terms_x' ..).2 h)) j)

theorem not_deep (l : ε ≤ C.ε₀ / 3) (γ) : ¬C.Deep ε (ball γ (C.ε₀ / 6)) := by
  rintro ⟨Z, -, ne, sub, h⟩
  have z := h (C.ε₀ - 2 * ε) (C.ε₀ - 2 * ε) (by simpa using C.zero)
  have b := Grading.le_of_terms _ (sub.trans Set.inter_subset_right)
  simp only [plane_ball, Real.ball_eq_Ioo, Graded.grading_Ioo] at b
  exact ne (le_bot_iff.1 ((B.tripod 1).disjoint_piece (c := C.ε₀ - 2 * ε) (by linarith) (b.trans inf_le_right)
    (le_of_disjoint (r, 0) ((A.tripod 0).disjoint_piece (by linarith)) (b.trans inf_le_left) z)))

variable [Infinite B.Point]

theorem corank_ne_top (hε : 0 < ε) (l : ε ≤ C.ε₀ / 3) (n : ℝ) :
    excess {(r, 2), (r', 3)} ⊤ (ideal C.a C.b 2 3 ε ⊔ (A.tripod 2).x n) ≠ ∞ := by
  have h₁ : Lies {(r, 2), (r', 1)} ((A.swap 0 2).map C.Y) :=
    (A.swap 0 2).lies C.lies (by rw [Set.image_pair, A.swap_leg, A.swap_leg_of_ne 0 2]; rfl)
  have h₂ : Lies {(r, 2), (r', 3)} (copy A B C.Y) := (B.swap 1 3).lies h₁ (by rw [Set.image_pair, B.swap_leg, B.swap_leg_of_ne 1 3]; rfl)
  refine Product.corank_zeros (by decide) C.a C.b 0 hε h₂ (w := C.w) ?_ (fun h => ?_) (fun j => ?_) n
  · refine ((copy A B).monotone (C.le_deg.trans inf_le_right)).trans_eq ?_
    rw [copy, OrderIso.trans_apply, A.swap_fixed 0 2 _]; exact B.swap_deg 1 3 1 _
  · obtain ⟨β, hβ, e⟩ := C.axis_fst
    rw [← copy_fst (B := B), OrderIso.le_iff_le] at h
    exact hε.not_ge (e ▸ (Graded.terms_x ..).1 h β hβ)
  · rw [← copy_fst (B := B), ← copy_snd (A := A), ← OrderIso.map_sup, OrderIso.le_iff_le]
    exact C.general (C.zero.trans (sup_le_sup ((A.tripod 0).flag_x.anti (by linarith)) ((B.tripod 1).flag_x.anti (by linarith)))) j

variable [Infinite A.Point]

theorem exists_deep (hε : 0 < ε) (l : ε ≤ C.ε₀ / 3) : ∃ τ > 0, (∃ β ∈ face C.terms τ, ∃ γ ∈ face C.terms τ, C.ε₀ / 6 ≤ dist β γ) ∧
    ∀ O, IsOpen O → face C.terms τ ⊆ O → C.Deep ε O := by
  obtain ⟨p, hp, p₀⟩ := C.axis_snd
  obtain ⟨q, hq, q₀⟩ := C.axis_fst
  obtain ⟨n, hn, np, nq⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_gt_atTop (3 * p.1)).and (eventually_gt_atTop (3 * q.2)))).exists
  have h := mt (eq_top_of_stable C.a_ne C.b_ne hn (C.corank_ne_top hε l n)) (C.ne_top hε)
  set 𝔟 := ideal C.a C.b 2 3 ε ⊔ ((A.tripod 2).x (n + 1) ⊔ (B.tripod 3).x (n + 1))
  rw [← (A.tripod 2).plane_x (B.tripod 3).1 (by legs) n, ← (A.tripod 2).plane_x' (B.tripod 3).1 (by legs) n, ← Grading.union] at h
  obtain ⟨ξ, hξ, far, ξ₁, ξ₂⟩ := exists_mem_survivingMonomials h
  obtain ⟨β, hβ, β₁, β₂⟩ : ∃ β ∈ C.terms, 3 * β.1 < ξ.1 ∧ 3 * β.2 < ξ.2 :=
    far.elim (fun h => ⟨p, hp, np.trans_le h, by linarith⟩) fun h => ⟨q, hq, by linarith, nq.trans_le h⟩
  have hS : survivingMonomials (plane A B 2 3) 𝔟 ⊆ .Icc 0 (n + 1) ×ˢ .Icc 0 (n + 1) := by
    refine (survivingMonomials_subset (isClosed_Icc.prod isClosed_Icc).isOpen_compl (le_sup_of_le_right ?_)).trans (compl_compl _).le
    rw [← (A.tripod 2).plane_x (B.tripod 3).1 (by legs), ← (A.tripod 2).plane_x' (B.tripod 3).1 (by legs), ← Grading.union]
    refine Graded.plane_mono _ _ _ fun a b ha hb m => or_iff_not_and_not.2 fun h => ?_
    exact m ⟨⟨ha.le, le_of_not_ge h.1⟩, hb.le, le_of_not_ge h.2⟩
  obtain ⟨γ, hγ, ν, ν₁, ν₂, hs, τ, hτ, H⟩ := exists_face C.isCompact C.nonneg
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset isClosed_survivingMonomials hS) hξ hβ β₁ β₂
  have deep (O) (o : IsOpen O) (s : face C.terms τ ⊆ O) : C.Deep ε O :=
    C.deep (𝔟 := 𝔟) (by unfold 𝔟; legs) hε le_sup_left ν₁ ν₂ hγ hs o fun β a b => s (H β a b)
  obtain ⟨β, hβ, d⟩ := Set.not_subset.1 (mt (deep _ isOpen_ball) (C.not_deep l γ))
  exact ⟨τ, hτ, ⟨β, hβ, γ, H γ hγ hs, not_lt.1 d⟩, deep⟩

theorem exists_edge (C : Curve A B) : ∃ τ > 0, ∃ c > 0, ∀ η > 0, ∃ Z, Lies {(r, 0), (r', 1)} Z ∧ Z ≠ ⊥ ∧
    (∀ p ∈ (plane A B 0 1).terms Z, weight τ p ∈ Set.Icc c (c + η)) ∧
    ∀ u v, u + τ * v ≤ c - η → Z ≤ (A.tripod 0).m u ⊔ (B.tripod 1).m v := by
  have pos := C.pos
  obtain ⟨k, K, hk, hK⟩ := slope_mem C.isCompact C.nonneg C.axis_fst C.axis_snd (r := C.ε₀ / 6) (by positivity)
  have ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∃ τ ∈ Set.Icc k K, ∀ O, IsOpen O → face C.terms τ ⊆ O → C.Deep ε O := by
    filter_upwards [Ioc_mem_nhdsGT (show 0 < C.ε₀ / 3 by positivity)] with ε h
    obtain ⟨τ, hτ, ⟨β, hβ, γ, hγ, d⟩, h⟩ := C.exists_deep h.1 h.2
    exact ⟨τ, hK τ hτ β hβ γ hγ d, h⟩
  obtain ⟨σ, hσ⟩ := ev.choice
  obtain ⟨τ, hτ, cl⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently (hσ.mono fun _ h => h.1).frequently
  replace hτ := hk.trans_le hτ.1
  have cont : Continuous (weight τ) := by unfold weight; fun_prop
  obtain ⟨γ, hγ, min⟩ := C.isCompact.exists_isMinOn ((plane A B 0 1).terms_nonempty.2 C.ne_bot) cont.continuousOn
  refine ⟨τ, hτ, weight τ γ, ?_, fun η hη => ?_⟩
  · obtain ⟨_, _⟩ := Graded.terms_nonneg _ _ _ hγ
    unfold weight
    rcases (Graded.terms_x_sup ..).1 C.zero γ hγ with h | h <;> nlinarith
  have near : ∀ᶠ σ in 𝓝 τ, ∀ β ∈ C.terms, weight τ β < weight τ γ + η ∨ weight σ γ < weight σ β := by
    refine C.isCompact.eventually_forall_of_forall_eventually fun β _ => ?_
    obtain h | h := lt_or_ge (weight τ β) (weight τ γ + η)
    · refine .mono (ContinuousAt.eventually_lt ?_ ?_ ?_) fun _ => .inl
      exacts [by fun_prop, by fun_prop, h]
    · refine .mono (ContinuousAt.eventually_lt ?_ ?_ ?_) fun _ => .inr
      exacts [by unfold weight; fun_prop, by unfold weight; fun_prop, (lt_add_of_pos_right _ hη).trans_le h]
  have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * ε * (1 + τ) < η :=
    nhdsWithin_le_nhds (ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa))
  obtain ⟨ε, near, ⟨-, deep⟩, small⟩ := ((cl.frequently near).and_eventually (hσ.and small)).exists
  obtain ⟨Z, hZ, ne, sub, zero⟩ := deep {β | weight τ β < weight τ γ + η} (isOpen_lt cont continuous_const)
    fun β h => (near β h.1).resolve_right (h.2 γ hγ).not_gt
  refine ⟨Z, hZ, ne, fun p h => ⟨min (sub h).1, le_of_lt (sub h).2⟩, fun u v h => zero u v
    ((Graded.terms_x_sup _ _ (by legs)).2 fun p hp => ?_)⟩
  have : weight τ γ ≤ p.1 + τ * p.2 := min hp
  by_contra! n
  linarith [n.1, mul_lt_mul_of_pos_left n.2 hτ]

end GaussianFoundations.Lines.Tangent.Curve

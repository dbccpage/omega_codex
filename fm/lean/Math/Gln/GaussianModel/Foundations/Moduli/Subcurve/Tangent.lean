import Gln.GaussianModel.Foundations.Moduli.Regular.Tame
import Gln.GaussianModel.Foundations.Moduli.Tripod.SameLimit

noncomputable section
namespace GaussianFoundations.Moduli.Subcurve
open Lin.Sub Filter Topology Set Sheaf Places MeasureTheory GaussianFoundations.Flow
variable {L : Lin} [World L] {ι κ α : Type} [Finite ι] [Finite κ] [Finite α] {ρ : ℝ}

theorem pi_le {X Y : α → L.Sub ι} (h : ∀ a, X a ≤ Y a) : Lin.Sub.pi X ≤ .pi Y := fun _ m => Lin.Sub.mem_pi.2 fun a => h a (Lin.Sub.mem_pi.1 m a)

theorem pi_le_sup {X Y Y' : α → L.Sub ι} (h : ∀ a, X a ≤ Y a ⊔ Y' a) : Lin.Sub.pi X ≤ .pi Y ⊔ .pi Y' := fun x m => by
  choose y a y' a' e using fun a => Lin.Sub.mem_sup.1 (h a (Lin.Sub.mem_pi.1 m a))
  exact Lin.Sub.mem_sup.2 ⟨fun p => y p.1 p.2, Lin.Sub.mem_pi.2 a, fun p => y' p.1 p.2, Lin.Sub.mem_pi.2 a', funext fun p => congrFun (e p.1) p.2⟩

theorem le_total (y : ℝ → L.Sub ι) (z : ℝ → L.Sub κ) {a w} (m : a ∈ Icc 0 w) : (y a).tens (z (w - a)) ≤ total y z w :=
  Flag.le_lub (fun a : Icc 0 w => (y a).tens (z (w - a))) ⟨a, m⟩

theorem inf_total_le {y : ℝ → L.Sub ι} {z : ℝ → L.Sub κ} (hy : Antitone y) (hz : Antitone z) {t w : ℝ} (p : 0 ≤ t) {P}
    (h : ∀ a ∈ Icc 0 w, a ≤ t → (y a).tens (z (w - a)) ≤ P) : (z (w - t)).right ι ⊓ total y z w ≤ P := by
  obtain l | l := _root_.le_total w t
  · exact inf_le_right.trans (Flag.lub_le fun a => h a a.2 (a.2.2.trans l))
  have : total y z w ≤ P ⊓ (z (w - t)).right ι ⊔ (y t).left κ := Flag.lub_le fun a => by
    obtain k | k := _root_.le_total a.1 t
    · exact le_sup_of_le_left (le_inf (h a a.2 k) (inf_le_right.trans (pi_le fun _ => hz (by linarith))))
    · exact le_sup_of_le_right (inf_le_left.trans (by gcongr; exact hy k))
  grw [this, inf_comm, sup_inf_assoc_of_le _ inf_le_right]
  exact sup_le inf_le_left (h t ⟨p, l⟩ le_rfl)

variable [Sheaves L] [Places L] {c c' : SmoothCurve L} {φ ψ : line → ℝ} {χ : ℝ → ℝ} {s : Stage}

def theta (h : ℝ) : line → ℝ := onLine ((Icc 0 h).indicator fun ξ => Real.exp (-ξ))

theorem profile_theta (h) : IsProfile (theta h) := isProfile_onLine.2 ⟨indicator_nonneg fun _ _ => (Real.exp_pos _).le,
  (integrable_indicator_iff measurableSet_Icc).2 (Continuous.integrableOn_Icc (by fun_prop)), .intro isCompact_Icc fun _ m => indicator_of_notMem m _⟩

theorem disjoint_legs (c : SmoothCurve L) : Disjoint c.σ.sites (c.second '' c.σ.sites) :=
  let ⟨g, h⟩ := Site.exists_disjoint c.σ.countable c.σ.countable
  (Classical.epsilon_spec (p := fun g : Equiv.Perm Site => Disjoint (g '' c.σ.sites) c.σ.sites) ⟨g, h.symm⟩).symm

theorem germ_eq (c : SmoothCurve L) (s a) : c.germ s a = c.K s.k (max a 0 • theta s.h) := rfl

theorem antitone_germ (c : SmoothCurve L) (s) : Antitone (c.germ s) := fun _ _ l =>
  c.K_anti ((profile_theta _).smul (le_max_right ..)) ((profile_theta _).smul (le_max_right ..))
    (smul_le_smul_of_nonneg_right (max_le_max_right 0 l) (profile_theta s.h).1) _

theorem order_anti (c : SmoothCurve L) (s) {w w'} (p : 0 ≤ w) (l : w ≤ w') : c.order s w' ≤ c.order s w := Flag.lub_le fun a => by
  refine le_trans ?_ (le_total _ _ (a := min a w) ⟨le_min a.2.1 p, min_le_right ..⟩)
  refine inf_le_inf (by gcongr; exact antitone_germ c s (min_le_left ..)) (pi_le fun _ => Lax.mono _ (antitone_germ c s ?_))
  rcases min_choice a.1 w with e | e <;> linarith [a.2.2]

theorem tendsto_stages (tame : ∀ χ, c'.Tame χ → c.Tame χ) (p : 0 < ρ) {N : ℕ} (l : 1 ≤ N * ρ) :
    Tendsto (fun s : Stage => ⟨s.χ, ρ * s.w, ρ * s.δ, N * s.n, s.h, s.k⟩) c'.stages c.stages := by
  have t : Tendsto (fun I : ℝ × ℝ × ℕ => (ρ * I.1, ρ * I.2.1, N * I.2.2)) (⨅ j : ℕ, 𝓟 {(w, δ, n) : ℝ × ℝ × ℕ | j ≤ w ∧ 0 < δ ∧ j * δ ≤ 1 ∧ 1 ≤ n * δ})
      (⨅ j : ℕ, 𝓟 {(w, δ, n) : ℝ × ℝ × ℕ | j ≤ w ∧ 0 < δ ∧ j * δ ≤ 1 ∧ 1 ≤ n * δ}) := tendsto_iInf.2 fun j => by
    obtain ⟨i, h⟩ := exists_nat_ge (max (j / ρ) (j * ρ))
    rw [max_le_iff, div_le_iff₀ p] at h
    refine tendsto_iInf' i (tendsto_principal_principal.2 fun ⟨w, δ, n⟩ ⟨a, b, d, e⟩ => ⟨?_, ?_, ?_, ?_⟩) <;> push_cast <;> nlinarith [h.1, h.2]
  intro S m
  refine eventually_bind.2 (((eventually_bind.1 m).filter_mono (iInf₂_mono fun r _ => principal_mono.2 ?_)).mono fun χ m => ?_)
  · exact fun χ h => ⟨tame χ h.1, h.2⟩
  exact eventually_bind.2 ((t.eventually (eventually_bind.1 m)).mono fun I m => m)

theorem eventually_wide (c : SmoothCurve L) (C : ℝ) :
    ∀ᶠ s in c.stages, c.Tame s.χ ∧ 0 ≤ s.w ∧ 0 < s.δ ∧ C * (s.w + s.n * s.δ) * ∫ σ, theta s.h σ ≤ s.k := by
  simp only [SmoothCurve.stages, eventually_bind, eventually_map]
  refine Eventually.mono (mem_iInf_of_mem 1 (mem_iInf_of_mem one_pos (mem_principal_self _))) fun χ t => ?_
  refine Eventually.mono (mem_iInf_of_mem 0 (mem_principal_self _)) fun I m => .of_forall fun h => ?_
  exact (tendsto_natCast_atTop_atTop.eventually_ge_atTop _).mono fun k l => ⟨t.1, by simpa using m.1, m.2.1, l⟩

structure Under (c' c : SmoothCurve L) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  alg : c'.Alg ≤ c.Alg
  sites : c'.σ.sites = c.σ.sites
  Γ {ι : Type} [Finite ι] (k) (F : L.Sheaf ι) : c'.σ.Γ k F = c.σ.Γ k F
  le {φ : line → ℝ} : IsProfile φ → ∀ k, c'.K k φ ≤ c.K k (ρ • φ)
  sup {φ ψ : line → ℝ} : IsProfile φ → IsProfile ψ → ρ • φ ≤ ψ → ∀ {k : ℕ}, (∫ σ, φ σ) + ∫ σ, ψ σ ≤ k → c'.K k φ ⊔ c.K k ψ = c.K k (ρ • φ)

abbrev scale (ρ : ℝ) (s : Stage) : Stage := ⟨s.χ, ρ * s.w, ρ * s.δ, s.n, s.h, s.k⟩

namespace Under
variable (b : Under c' c ρ)
include b

theorem tame (h : c'.Tame χ) : c.Tame χ := by
  have p := h.profile.smul b.pos.le
  have n := h.energy.continuous.const_smul ρ
  obtain ⟨A, t, -, one⟩ := c.square.energy.exists_one_le p.compact isOpen_univ (subset_univ _)
  obtain ⟨M, le⟩ := n.bddAbove_range_of_hasCompactSupport p.compact
  have pos := (p.1 1).trans (le ⟨1, rfl⟩)
  have fin : c.square.Fin (M • A) := (t.smul pos).fin
  obtain ⟨k, wide⟩ := exists_nat_gt (max (Rules.mass (ρ • onLine χ)) ((∫ σ, onLine χ σ) + ∫ σ, (M • A) σ))
  rw [max_lt_iff] at wide
  have e := b.sup h.profile fin.profile (fun σ => by
    by_cases z : (ρ • onLine χ) σ = 0
    exacts [z.trans_le (fin.profile.1 σ), (le ⟨σ, rfl⟩).trans (le_mul_of_one_le_right pos (one σ (subset_tsupport _ z)))]) wide.2.le
  have : c.Tame (ρ • χ) := c.tame_iff.2 ⟨(c.square_fin_iff_subbundle (.of_continuous p n) wide.1 le_rfl).2
    (Bdl.inf (e ▸ Bdl.sup (h.bdl k) (c.finiteHeight_K_of_fin fin k)) (by simp)), n⟩
  simpa [b.pos.ne'] using this.smul (inv_pos.2 b.pos).le

theorem kernel_le (p : IsProfile φ) (k a) : c'.K k (max a 0 • φ) ≤ c.K k (max (ρ * a) 0 • φ) := by
  simpa [smul_smul, mul_max_of_nonneg _ _ b.pos.le] using b.le (p.smul (le_max_right a 0)) k

theorem germ_le (s a) : c'.germ s a ≤ c.germ s (ρ * a) := b.kernel_le (profile_theta _) ..

theorem second : c'.second = c.second := by simp only [SmoothCurve.second, b.sites]

theorem copy_le (s a) : perm c'.second (c'.germ s a) ≤ perm c.second (c.germ s (ρ * a)) := by simpa [b.second] using b.germ_le s a

theorem order_le (s w) : c'.order s w ≤ c.order s (ρ * w) := Flag.lub_le fun a =>
  le_trans (by rw [← mul_sub]; gcongr; exacts [b.germ_le .., b.copy_le ..]) (le_total _ _ (a := ρ * a) ⟨mul_nonneg b.pos.le a.2.1, by grw [a.2.2]; exact b.pos.le⟩)

theorem diagonal_le (t : c'.Tame s.χ) (a) : c'.diagonal s a ≤ c.diagonal s (ρ * a) := by
  have d := disjoint_legs c
  have dom {X : L.Sub (Fin s.k)} (a : c.Alg X) (o : On c.σ.sites X) :=
    c.σ.dom_sheaf (c.reg_of_alg ((c.alg_perm (g := c.second)).2 a)) (On.compl (On.image o _) d)
  rw [SmoothCurve.diagonal, b.Γ, b.second]
  refine c.σ.Γ_mono (dom (b.alg (c'.alg_K _ _)) (b.sites ▸ c'.on_K _ _)) (dom (c.alg_K _ _) (c.on_K _ _))
    (le_sheaf (Invariant.bdl_perm _ (((b.tame t).smul (le_max_right ..)).bdl _)) ?_)
  rw [sat_sheaf (Invariant.bdl_perm _ ((t.smul (le_max_right ..)).bdl _)), Emb.le_iff]
  exact b.kernel_le t.profile ..

theorem onto {w N t : ℝ} (hw : 0 ≤ w) (l : w ≤ N) (p : 0 ≤ t) (wide : (1 + ρ) * N * ∫ σ, theta s.h σ ≤ s.k) :
    ((perm c.second (c.germ s (ρ * w - ρ * t))).right _ ⊔ c.order s (ρ * N)) ⊓ c.order s (ρ * w) ≤
      (perm c'.second (c'.germ s (w - t))).right _ ⊓ c'.order s w ⊔ c.order s (ρ * N) := by
  have pos := b.pos
  have hN := hw.trans l
  have θ := profile_theta s.h
  have anti : Antitone fun a => perm c.second (c.germ s a) := fun _ _ l => by simpa using antitone_germ c s l
  have sum {a} (m : a ∈ Icc 0 w) : c.germ s (ρ * a) = c'.germ s a ⊔ c.germ s (ρ * N) := by
    simp only [germ_eq, max_eq_left m.1, max_eq_left (mul_nonneg pos.le m.1), max_eq_left (mul_nonneg pos.le hN)]
    rw [b.sup (θ.smul m.1) (θ.smul (by positivity)), smul_smul]
    · rw [smul_smul]; exact smul_le_smul_of_nonneg_right (by grw [m.2, l]) θ.1
    · simp only [Pi.smul_apply, smul_eq_mul, integral_const_mul]
      linarith [mul_le_mul_of_nonneg_right (m.2.trans l) (integral_nonneg θ.1 : 0 ≤ ∫ σ, theta s.h σ)]
  have left : (c.germ s (ρ * N)).left _ ≤ c.order s (ρ * N) :=
    le_trans (by simp [germ_eq c s 0, tens]) (le_total _ _ (right_mem_Icc.2 (by positivity)))
  have right : (perm c.second (c.germ s (ρ * N))).right _ ≤ c.order s (ρ * N) :=
    le_trans (by simp [germ_eq c s 0, tens]) (le_total _ _ (left_mem_Icc.2 (by positivity)))
  rw [sup_comm, sup_inf_assoc_of_le _ (order_anti c s (by positivity) (mul_le_mul_of_nonneg_left l pos.le))]
  refine sup_le le_sup_right (inf_total_le (antitone_germ c s) anti (by positivity) fun a m k => ?_)
  obtain ⟨a, rfl⟩ : ∃ x, ρ * x = a := ⟨_, mul_div_cancel₀ a pos.ne'⟩
  replace m : a ∈ Icc 0 w := by simpa [pos] using m
  have d := disjoint_legs c
  have i {X Y : L.Sub (Fin s.k)} (o : On c.σ.sites X) (o' : On c.σ.sites Y) : Indep X (perm c.second Y) := On.indep o (On.image o' _) d
  have o a : On c.σ.sites (c.germ s a) := c.on_K _ _
  have o' a : On c.σ.sites (c'.germ s a) := b.sites ▸ c'.on_K _ _
  rw [sum m, sup_tens (i (o' _) (o _)) (i (o _) (o _)), ← mul_sub, sum (a := w - a) ⟨sub_nonneg.2 m.2, sub_le_self _ m.1⟩, Hom.map_sup,
    tens_sup (i (o' _) (o' _)) (i (o' _) (o _))]
  refine sup_le (sup_le_sup ?_ (inf_le_right.trans right)) (le_sup_of_le_right (inf_le_left.trans left))
  rw [← b.second]
  exact le_inf (inf_le_right.trans (pi_le fun _ => Lax.mono _ (antitone_germ c' s (by linarith [le_of_mul_le_mul_left k pos]))))
    (le_total _ (fun a => perm c'.second (c'.germ s a)) m)

theorem close [Tripod.Quotients] {ε} (p : 0 < ε) : ∃ δ > 0, ∀ᶠ s in c'.stages, (c'.tripod s c'.self).Close δ (c'.tripod s c'.self) →
    ((c.tripod (scale ρ s) c.self).rescale ρ⁻¹).Near δ → (c'.tripod s c'.self).Close ε ((c.tripod (scale ρ s) c.self).rescale ρ⁻¹) := by
  have pos := b.pos
  obtain ⟨δ, q, h⟩ := Tripod.Quotients.out (ρ ^ 2) (by positivity) ε p
  refine ⟨δ, q, (eventually_wide c' (1 + ρ)).mono fun s ⟨tame, hw, hδ, wide⟩ self near => ?_⟩
  have e₁ : c.order (scale ρ s) = c.order s := rfl
  have e₂ : c.germ (scale ρ s) = c.germ s := rfl
  have e₃ : c.diagonal (scale ρ s) = c.diagonal s := rfl
  have e₄ (i : ℝ) : ρ * s.w + i * (ρ * s.δ) = ρ * (s.w + i * s.δ) := by ring
  have e₅ (t : ℝ) : t / ρ⁻¹ = ρ * t := by simp [mul_comm]
  have slab {X Y w w'} (l : X ≤ Y) := inf_le_inf (sup_le_sup l (b.order_le s w')) (b.order_le s w)
  refine h self near ?_ ?_ (fun t => ⟨?_, ?_, ?_⟩) fun t m => ?_ <;>
    simp only [SmoothCurve.tripod, Rough.rescale, SmoothCurve.self_apply, e₁, e₂, e₃, e₄, e₅, ← mul_add]
  · ring
  · exact pi_le fun _ => slab le_rfl
  · exact pi_le fun _ => slab (pi_le fun _ => mul_sub ρ .. ▸ b.copy_le ..)
  · exact pi_le fun _ => slab (by gcongr; exact b.germ_le ..)
  · exact pi_le fun _ => slab (b.diagonal_le tame _)
  · refine pi_le_sup fun i => le_trans ?_ (sup_le_sup (inf_le_inf_right _ le_sup_left)
      (le_inf le_sup_right (order_anti c s (by positivity) (mul_le_mul_of_nonneg_left (by linarith) pos.le))))
    refine b.onto (by positivity) (by linarith) m.1 (le_trans ?_ wide)
    have : (i : ℝ) + 1 ≤ s.n := mod_cast i.2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)) (integral_nonneg (profile_theta _).1)

theorem sameTangent [Tripod.Quotients] [Transitive] [Converges] : c'.SameTangent c ρ⁻¹ c'.self c.self := by
  have cauchy (c : SmoothCurve L) : Tripod.Same c.stages c.stages (c.tripod · c.self) (c.tripod · c.self) := fun ε p =>
    (Converges.out c 0 one_pos p).mono fun s h => by
      have e : c.tripod s.2 (c.shift 0 c.self) = c.tripod s.2 c.self := by simp [SmoothCurve.tripod, SmoothCurve.flow]
      simpa [e] using h L c.self (fun _ _ _ _ _ _ _ => rfl) fun ξ m h => m.1.ne' <| by
        simpa using congrArg line.pos (c.injective ((c.tr_code _ _).symm.trans (h _ (c.alg_code 1))))
  have old := (cauchy c).rescale (inv_pos.2 b.pos)
  refine Tripod.Same.of_frequently (fun ι _ _ => (c.C.ample.packing ι).imp fun _ h => ⟨h.1, trivial⟩) (cauchy c') old fun ε p => ?_
  obtain ⟨N, l⟩ := exists_nat_ge (max 1 (1 / ρ))
  rw [max_le_iff, div_le_iff₀ b.pos] at l
  have t := tendsto_stages (fun _ => b.tame) b.pos l.2
  have t' := tendsto_stages (c := c') (fun _ => id) one_pos (N := N) (by simpa using l.1)
  simp only [one_mul] at t'
  obtain ⟨δ, q, h⟩ := b.close p
  refine (t'.prodMk t).frequently (Eventually.frequently ?_)
  filter_upwards [t'.eventually h, t'.eventually ((cauchy c').self q), t.eventually (old.self q)] with s h self near using h self near.left

end Under
end GaussianFoundations.Moduli.Subcurve

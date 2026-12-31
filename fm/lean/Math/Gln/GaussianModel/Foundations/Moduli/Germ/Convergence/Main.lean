import Gln.GaussianModel.Foundations.Moduli.Germ.Convergence.JointLimits

noncomputable section
namespace GaussianFoundations.Moduli.Germ.Stages
open Set Filter Topology
open Real (exp exp_pos)
variable {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L) (ℓ : ℝ) {ε δ : ℝ} {p q : ℝ × Stage}

def Linked (ε : ℝ) (p q : ℝ × Stage) : Prop := Agree c ℓ ε p p ∧ Agree c ℓ ε q q ∧ Agree c ℓ ε p q

theorem exists_trans [Transitive] (pos : 0 < ε) : ∃ δ > 0, δ ≤ ε ∧ ∀ {p q r}, Linked c ℓ δ p q → Linked c ℓ δ q r → Linked c ℓ ε p r := by
  obtain ⟨δ, d, t⟩ := Transitive.out ε pos
  have m := lt_min d pos; have l := min_le_left δ ε; have l' := min_le_right δ ε
  refine ⟨_, m, l', fun h k => ⟨fun Ω _ _ x r f => (h.1 Ω x r f).mono m l', fun Ω _ _ x r f => (k.2.1 Ω x r f).mono m l', fun Ω _ _ x r f => ?_⟩⟩
  exact t Ω _ _ _ _ _ _ (fun ι _ _ => let ⟨Φ, p, m⟩ := c.C.ample.packing ι; ⟨x Φ, x.isPacking m p, trivial⟩)
    ((h.1 Ω x r f).mono m l) ((k.1 Ω x r f).mono m l) ((k.2.1 Ω x r f).mono m l) ((h.2.2 Ω x r f).mono m l) ((k.2.2 Ω x r f).mono m l)

variable {c ℓ}

theorem Linked.symm (h : Linked c ℓ ε p q) : Linked c ℓ ε q p := ⟨h.2.1, h.1, fun Ω _ _ x r f => (h.2.2 Ω x r f).symm⟩

theorem Linked.mono (h : Linked c ℓ δ p q) (pos : 0 < δ) (l : δ ≤ ε) : Linked c ℓ ε p q :=
  have m {p q} (h : Agree c ℓ δ p q) : Agree c ℓ ε p q := fun Ω _ _ x r f => (h Ω x r f).mono pos l
  ⟨m h.1, m h.2.1, m h.2.2⟩

variable (c) in
theorem linked [Strips] [FormFamily c] (pos : 0 < ℓ) (p : 0 < ε) : ∃ j, ∀ a a' : Start, a.Good c ℓ j ε → a'.Good c ℓ j ε →
    ∀ᶠ h : ℝ × ℝ in 𝓝[>] 0 ×ˢ 𝓝[>] 0, ∀ᶠ k : ℕ × ℕ in atTop ×ˢ atTop, Linked c ℓ (5 * ε) (a.at h.1 k.1) (a'.at h.2 k.2) :=
  (joint c pos p).imp fun j h a a' g g' => by
    filter_upwards [(h a a g g).diag_of_prod.prod_inl _, (h a' a' g' g').diag_of_prod.prod_inr _, h a a' g g'] with _ h₁ h₂ h₃
    exact (h₁.diag_of_prod.prod_inl _).and ((h₂.diag_of_prod.prod_inr _).and h₃)

variable (c) in
theorem agree [Transitive] [Strips] [FormFamily c] (pos : 0 < ℓ) (p : 0 < ε) (ξ ξ' : ℝ) :
    ∀ᶠ s in c.stages ×ˢ c.stages, Agree c ℓ ε (ξ, s.1) (ξ', s.2) := by
  obtain ⟨δ₁, p₁, -, t₁⟩ := exists_trans c ℓ p
  obtain ⟨δ₂, p₂, l₂, t₂⟩ := exists_trans c ℓ p₁
  obtain ⟨δ₃, p₃, l₃, t₃⟩ := exists_trans c ℓ p₂
  obtain ⟨η, p₄, l⟩ := exists_between (lt_min (div_pos p₃ (by norm_num : (0 : ℝ) < 5)) (lt_min (exp_pos ξ) (exp_pos ξ')))
  simp only [lt_min_iff] at l
  have weak {p q} (h : Linked c ℓ (5 * η) p q) : Linked c ℓ δ₃ p q := h.mono (by positivity) (by linarith)
  obtain ⟨j, link⟩ := linked c pos p₄
  have first {ξ} (long : η ≤ exp ξ) :
      ∀ᶠ s in c.stages, ∃ a : Start, a.Good c ℓ j η ∧ ∀ᶠ h in 𝓝[>] 0, ∀ᶠ k in atTop, Linked c ℓ δ₂ (ξ, s) (a.at h k) := by
    have e := exp_pos ξ
    obtain ⟨i, l⟩ := exists_nat_ge (max (j / exp ξ) (j * exp ξ))
    rw [max_le_iff, div_le_iff₀ e] at l
    refine c.eventually_stages (by positivity : 0 < ℓ / 3) i fun χ t o s w δ n far d fine len => ?_
    have g : Start.Good c ℓ ⟨ξ, χ, w, δ, n⟩ j η := by
      refine ⟨fun h k => ⟨t, o, i.cast_nonneg.trans far, d, Nat.pos_of_ne_zero fun (e : n = 0) => by norm_num [e] at len, h, k⟩, s, ?_, ?_, ?_, ?_⟩ <;>
        simp only [Start.cuts, cuts] <;> nlinarith [l.1, l.2]
    filter_upwards [(link _ _ g g).diag_of_prod, (link _ _ g g).curry] with h same less
    filter_upwards [same.curry] with k same
    exact ⟨_, g, less.mono fun h' less => (same.and less.diag_of_prod).mono fun k' h => t₃ (weak h.1) (weak h.2)⟩
  filter_upwards [(first l.2.1.le).prod_mk (first l.2.2.le)] with s ⟨⟨a, g, h₁⟩, a', g', h₂⟩
  obtain ⟨h, h₁, h₂, h₃⟩ := (h₁.and (h₂.and (link a a' g g').diag_of_prod)).exists
  obtain ⟨k, h₁, h₂, h₃⟩ := (h₁.and (h₂.and h₃.diag_of_prod)).exists
  exact (t₁ (t₂ h₁ ((weak h₃).mono p₃ l₃)) (h₂.symm.mono p₂ l₂)).2.2

instance converges [Transitive] [Strips] [∀ {L : Lin} [World L] [Sheaves L] [Places L] (c : SmoothCurve L), FormFamily c] : Converges where
  out c _ _ ξ pos p := (agree c pos p 0 ξ).mono fun s h Ω _ _ x r f => by
    have : c.tripod s.1 (c.shift 0 x) = c.tripod s.1 x := by simp [c.tripod_eq, SmoothCurve.flow]
    simpa [this] using h Ω x r f

end GaussianFoundations.Moduli.Germ.Stages

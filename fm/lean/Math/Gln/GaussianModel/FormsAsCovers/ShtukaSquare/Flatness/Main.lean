import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.Flatness.TriangularRank

noncomputable section
namespace FormsAsCovers.Blur
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Filter Topology Submodule
open scoped ENNReal

variable {R : Type} [Sections R] {𝔾 : Type} [Group 𝔾] [MulSemiringAction 𝔾 R] {𝓜 : AddSubgroup R} {e f u f' u' m : R} {t w T C : ℝ}

variable (𝔾) in
def Equivariant (𝓜 𝔤 : Set R) : Prop :=
  ∀ g : 𝔾, ∃ a a' : (consts R)ˣ, (∀ f ∈ 𝓜, a.1 * g • f * a'.1 ∈ 𝓜) ∧ ∀ u ∈ 𝔤, a.1 * g • u ∈ 𝔤

theorem Space.Symmetric.len_row {Y : Space R} (h : Y.Symmetric 𝔾) (g : 𝔾) (a a' : (consts R)ˣ) (x : f ∈ Blur.sec R w) (y : u ∈ Blur.sec R w) (t) :
    Y.len (Y.row (a.1 * g • f * a'.1) (a.1 * g • u) t) = Y.len (Y.row f u t) := by
  rw [row, im_mul_unit, im, im, times_mul, times_mul, ← times_sup, Y.len_times (s := a.1.1) (a.isUnit.map (consts R).subtype)]
  simpa [iSup_bool_eq, row] using h.len g (s := fun j => cond j f u) (w := w) t (by simp [x, y])

namespace Geometry
variable (Y : Geometry R) {𝔤 : AddSubgroup R}

structure IsSystem (w : ℝ) (𝓜 : AddSubgroup R) : Prop where
  le : 𝓜 ≤ sec R w
  spectator {f : R} : f ∈ 𝓜 → ∃ S : Set Site, S.Countable ∧ ∀ c ∈ consts R, Lies Sᶜ c → c * f ∈ 𝓜
  closed {x : ℕ → R} : (∀ n, x n ∈ 𝓜) → ∀ᶠ L in Y.limits, L x ∈ 𝓜

structure IsColumns (w : ℝ) (𝔤 : AddSubgroup R) : Prop where
  le : 𝔤 ≤ sec R w
  mul {u c : R} : u ∈ 𝔤 → c ∈ consts R → u * c ∈ 𝔤
  closed {x : ℕ → R} : (∀ n, x n ∈ 𝔤) → ∀ᶠ L in Y.limits, L x ∈ 𝔤

variable {Y}

theorem IsColumns.isSystem (h : Y.IsColumns w 𝔤) : Y.IsSystem w 𝔤 := ⟨h.le, fun {f} m => (exists_lies f).imp fun S (k : S.Countable ∧ Lies S f) =>
  ⟨k.1, fun _ c l => (k.2.apart l disjoint_compl_right).comm.eq ▸ h.mul m c⟩, h.closed⟩

theorem exists_block (M : Y.IsSystem w 𝓜) (N : Y.IsSystem w 𝔤) (x : f ∈ 𝓜) (x' : f' ∈ 𝓜) (y : u ∈ 𝔤) (y' : u' ∈ 𝔤) (z : m ∈ 𝔤)
    (a : u * e = u) (b : u' * e = u') (c : m * e = m) : ∃ F ∈ 𝓜, ∃ U ∈ 𝔤, U * e = U ∧ ∀ t,
      Y.len (Y.row f u t) + (Y.G (Y.times m (Y.rowKer f' u' t)) (Y.row f u t)).toReal + Y.len (Y.row f' u' t) ≤ 2 * Y.len (Y.row F U t) ∧
        Y.len (Y.row f 0 t) + Y.len (Y.row f' 0 t) ≤ 2 * Y.len (Y.row F 0 t) := by
  obtain ⟨S₁, c₁, h₁⟩ := M.spectator x; obtain ⟨S₂, c₂, h₂⟩ := M.spectator x'
  obtain ⟨S₃, c₃, h₃⟩ := N.spectator y; obtain ⟨S₄, c₄, h₄⟩ := N.spectator y'; obtain ⟨S₅, c₅, h₅⟩ := N.spectator z
  obtain ⟨S, c₀, l⟩ := exists_lies (f, u, f', u', m)
  obtain ⟨E, units, h⟩ := exists_const_units R (Fin 2) (c₀.union (c₁.union (c₂.union (c₃.union (c₄.union c₅)))))
  have comm {x : R} (l : Lies S x) (i j) : x * E i j = E i j * x := (l.apart (h i j).2 (by simp +contextual [Set.disjoint_left])).comm.eq
  have F : E 0 0 * f + E 1 1 * f' ∈ 𝓜 := add_mem (h₁ _ (h ..).1 ((h ..).2.mono (by simp +contextual [Set.subset_def]))) (h₂ _ (h ..).1 ((h ..).2.mono (by simp +contextual [Set.subset_def])))
  have U : E 0 0 * u + E 1 1 * u' + E 0 1 * m ∈ 𝔤 :=
    add_mem (add_mem (h₃ _ (h ..).1 ((h ..).2.mono (by simp +contextual [Set.subset_def]))) (h₄ _ (h ..).1 ((h ..).2.mono (by simp +contextual [Set.subset_def])))) (h₅ _ (h ..).1 ((h ..).2.mono (by simp +contextual [Set.subset_def])))
  simp only [lies_prod] at l
  have key {u u' m : R} (l' : Lies S u ∧ Lies S u' ∧ Lies S m) (y : u ∈ 𝔤) (y' : u' ∈ 𝔤) (z : m ∈ 𝔤) (U : E 0 0 * u + E 1 1 * u' + E 0 1 * m ∈ 𝔤) (t) :
      Y.len (Y.row f u t) + (Y.G (Y.times m (Y.rowKer f' u' t)) (Y.row f u t)).toReal + Y.len (Y.row f' u' t) ≤
        2 * Y.len (Y.row (E 0 0 * f + E 1 1 * f') (E 0 0 * u + E 1 1 * u' + E 0 1 * m) t) := by
    have p := Y.row_le (M.le x) (N.le y) t
    have q : Y.times m (Y.rowKer f' u' t) ≤ _ := (Y.times_mono inf_le_left).trans (Y.im_le (N.le z) t)
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (Y.ne_top (Y.row_le (M.le F) (N.le U) t)))
      (Y.block (f := f) (f' := f') (u := u) (u' := u') (m := m) units (fun i j => (h i j).1) (fun x k => comm ((by simp [l, l'] : ∀ x ∈ [f, u, f', u', m], Lies S x) x k)) t)
    rwa [ENNReal.toReal_add (Y.ne_top (sup_le p q)) (Y.ne_top (Y.row_le (M.le x') (N.le y') t)), ← Space.len, Y.len_sup p q, ENNReal.toReal_mul] at this
  refine ⟨_, F, _, U, by simp only [add_mul, mul_assoc, a, b, c], fun t => ⟨key (by simp [l]) y y' z U t, ?_⟩⟩
  simpa using key (by simp) (zero_mem _) (zero_mem _) (zero_mem _) (by simp) t

theorem exists_kernel (c : e ∈ consts R) (i : e * e = e) (x : f ∈ sec R w) (y : u ∈ sec R w) (k : u * e = u)
    (count : Y.len (Y.row f u t) < Y.len (Y.im f t) + Y.len (Y.im e t)) : ∃ σ ∈ sec R t, ∃ b ∈ sec R t, σ ≠ 0 ∧ e * σ = σ ∧ u * σ = f * b := by
  obtain ⟨_, ⟨⟨ξ, m, rfl⟩, η, n, h : f • η = u • e • ξ⟩, z⟩ := exists_mem_ne_zero_of_ne_bot (p := Y.im e t ⊓ (Y.im f t).comap (Y.act u)) fun h => by
    rw [Space.row, Y.len_sup (Y.im_le x t) (Y.im_le y t), Space.im.eq_1 _ u, ← k, Y.times_mul, Space.times, Y.G.map_left, ← Y.G.self_inf, h] at count
    exact count.false
  rw [← mul_smul, k] at h
  obtain ⟨b, s, p, q⟩ := Y.kernel (g := ![u, -f]) (p := ![e, 0]) (ξ := ![ξ, η]) (t := t) (Fin.forall_fin_two.2 ⟨m, n⟩) (by simp [h]) (by simpa using z)
  exact ⟨e * b 0, const_mul_mem c (s 0), b 1, s 1, by simpa using q, by rw [← mul_assoc, i], by simpa [← mul_assoc, k, add_neg_eq_zero] using p⟩

theorem exists_row (sym : Y.Symmetric 𝔾) (hom : Y.Homogeneous 𝔾 C) (M : Y.IsSystem w 𝓜) (N : Y.IsColumns w 𝔤) (equi : Equivariant 𝔾 (𝓜 : Set R) 𝔤)
    (c : e ∈ consts R) (i : e * e = e) (pos : 0 < t) (le : C * t ≤ T) {f₀ : R} (x₀ : f₀ ∈ 𝓜)
    (count : ∀ f ∈ 𝓜, ∀ u ∈ 𝔤, Y.len (Y.row f u t) < Y.len (Y.im f₀ t) + Y.len (Y.im e t)) :
    ∃ f ∈ 𝓜, ∃ u ∈ 𝔤, u * e = u ∧ ∀ m ∈ 𝔤, ∀ s ∈ sec R T, ∃ b ∈ sec R T, ∃ b' ∈ sec R T, m * s = f * b + u * b' := by
  let P := {p : R × R // p.1 ∈ 𝓜 ∧ p.2 ∈ 𝔤 ∧ p.2 * e = p.2}
  let ℓ (p : P) (n : Option ℕ) : ℝ := n.elim (Y.len (Y.row p.1.1 0 t)) fun n => Y.len (Y.row p.1.1 p.1.2 (T + (n : ℝ)⁻¹))
  have lim {f u : ℕ → R} (x : ∀ n, f n ∈ 𝓜) (y : ∀ n, u n ∈ 𝔤) (t) :
      ∀ᶠ L in Y.limits, Tendsto (fun n => Y.len (Y.row (f n) (u n) t)) (hyperfilter ℕ) (nhds (Y.len (Y.row (L f) (L u) t))) := by
    simpa [iSup_bool_eq, Space.row] using Y.lim_len (x := fun j => cond j f u) (w := w) t (by simp [M.le (x _), N.le (y _)])
  obtain ⟨⟨⟨f, u⟩, x, y, k⟩, big, best⟩ := exists_pareto ℓ (fun n => Y.len (Y.Γ (w + n.elim t fun n => T + (n : ℝ)⁻¹)))
    (fun p => ⟨fun n => by cases n <;> exact Y.len_nonneg _, fun
      | none => Y.len_mono (Y.row_le (M.le p.2.1) (zero_mem _) _) le_rfl
      | some n => Y.len_mono (Y.row_le (M.le p.2.1) (N.le p.2.2.1) _) le_rfl⟩)
    (fun p => by
      have x := fun n => (p n).2.1; have y := fun n => (p n).2.2.1
      obtain ⟨L, a, b, c, d, z, l, l'⟩ := ((M.closed x).and <| (N.closed y).and <| (Y.lim_mul (fun n => (p n).1.2) fun _ => e).and <|
        (Y.lim_const e).and <| (Y.lim_const 0).and <| (lim x (fun _ => zero_mem _) t).and <|
          eventually_countable_forall.2 fun n : ℕ => lim x y (T + (n : ℝ)⁻¹)).exists
      rw [z] at l
      exact ⟨⟨(_, _), a, b, by simpa [d, Pi.mul_def, (p _).2.2.2] using c.symm⟩, fun | none => l | some n => l' n⟩)
    ⟨(f₀, 0), x₀, zero_mem _, zero_mul _⟩
  dsimp only at x y k
  obtain ⟨σ, sσ, b, sb, ne, fix, eq⟩ := exists_kernel (Y := Y) (t := t) c i (M.le x) (N.le y) k <| (count f x u y).trans_le <| by
    simpa [ℓ, Space.row] using big none
  refine ⟨f, x, u, y, k, fun m z s hs => ?_⟩
  have onto (n : ℕ) : Y.G (Y.im m (T + (n : ℝ)⁻¹)) (Y.row f u (T + (n : ℝ)⁻¹)) = 0 := by
    have gen := hom (t := T + (n : ℝ)⁻¹ - t) pos (by linarith [show 0 ≤ (n : ℝ)⁻¹ by positivity]) sσ ne
    rw [add_sub_cancel] at gen
    refine Y.G.zero_trans (nonpos_iff_eq_zero.1 ((Y.G.map_le (Y.act m) ..).trans gen.le)) ?_
    simp only [Submodule.map_iSup, Gauge.iSup_eq_zero]
    intro g γ
    obtain ⟨a, a', p, q⟩ := equi g
    have z' := N.mul (N.mul z γ.2) c
    obtain ⟨F, xF, U, yU, kU, block⟩ := exists_block (e := e) M N.isSystem x (p f x) y (q u y) z' k
      (by rw [mul_assoc, ← sym.const g c, ← smul_mul', k]) (by rw [mul_assoc, i])
    have same := sym.len_row g a a' (M.le x) (zero_mem _)
    rw [smul_zero, mul_zero] at same
    simp only [same, sym.len_row g a a' (M.le x) (N.le y)] at block
    have opt : Y.len (Y.row F U (T + (n : ℝ)⁻¹)) ≤ Y.len (Y.row f u (T + (n : ℝ)⁻¹)) := best ⟨(F, U), xF, yU, kU⟩ (fun
      | none => by dsimp [ℓ]; linarith [(block t).2]
      | some n => by dsimp [ℓ]; linarith [(block (T + (n : ℝ)⁻¹)).1.trans' (add_le_add_left (le_add_of_nonneg_right ENNReal.toReal_nonneg) _)]) (some n)
    have zero := (block (T + (n : ℝ)⁻¹)).1
    generalize T + (n : ℝ)⁻¹ = T' at opt zero ⊢
    refine nonpos_iff_eq_zero.1 ((Y.G.mono_left (X' := Y.times (m * γ * e) (Y.rowKer (a.1 * g • f * a'.1) (a.1 * g • u) T')) ?_).trans
      ((ENNReal.toReal_le_toReal (Y.ne_top ((Y.times_mono (X := Y.rowKer ..) inf_le_left).trans (Y.im_le (N.le z') _))) ENNReal.zero_ne_top).1 (by
        rw [ENNReal.toReal_zero]; linarith)))
    rintro _ ⟨_, ⟨ξ, mξ, rfl⟩, rfl⟩
    have mem {s} (h : s ∈ sec R t) : s • ξ ∈ Y.Γ T' := add_sub_cancel t T' ▸ Y.smul_mem h mξ
    refine ⟨(g • σ) • ξ, ⟨mem (sym.sec g sσ), _, mem (const_mul_mem a'⁻¹.1.2 (sym.sec g sb)), ?_⟩, ?_⟩
    · have : (a'.1 : R) * (a'⁻¹.1 * g • b) = g • b := by simp [← mul_assoc, ← Subring.coe_mul]
      simp only [DistribSMul.toLinearMap_apply, ← mul_smul, mul_assoc, this, ← smul_mul', eq]
    · have : e * g • σ = g • σ := by rw [← sym.const g c, ← smul_mul', fix]
      simp only [DistribSMul.toLinearMap_apply, ← mul_smul, mul_assoc, this]
  obtain ⟨b, sb, eq⟩ := Y.solve (g := fun j => cond j f u) (a := m * s) (t := T) <| .of_forall fun n => by
    rw [← Y.row_eq]; exact Y.G.zero_trans (Y.G.eq_zero (Y.im_mul_le m hs _)) (onto n)
  exact ⟨_, sb true, _, sb false, by simpa using eq.symm⟩

end Geometry
end FormsAsCovers.Blur

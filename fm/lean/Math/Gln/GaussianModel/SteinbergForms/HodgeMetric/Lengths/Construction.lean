import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.FrameMultiple

noncomputable section

namespace SteinbergForms.Cover.Lengths
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Topology Filling Lin.Sub

variable {G : DimGroup} {Φ : Width →L[ℝ] Width}

theorem exists_diagonal (mono : Monotone Φ) (pos : (Φ 1).Pos) (h : ∀ w : Width, w.Pos → G.vol (Φ w) = G.vol (Φ 1) * G.vol w) :
    ∃ σ : Equiv.Perm (Fin 2), ∀ w, Φ w = Φ 1 * w ∘ σ := by
  have e (w : Width) k : Φ w k = Φ ![1, 0] k * w 0 + Φ ![0, 1] k * w 1 := by
    nth_rw 1 [show w = w 0 • ![1, 0] + w 1 • ![0, 1] by simp [funext_iff]]
    rw [map_add, map_smul, map_smul]; simp [mul_comm]
  have nn {w} (l : 0 ≤ w) k : 0 ≤ Φ w k := by simpa using mono l k
  have q (w : Width) (p : w.Pos) : Φ w 0 * Φ w 1 = Φ 1 0 * Φ 1 1 * (w 0 * w 1) :=
    (pow_left_inj₀ (mul_nonneg (nn (p · |>.le) _) (nn (p · |>.le) _)) (mul_pos (mul_pos (pos _) (pos _)) (mul_pos (p _) (p _))).le G.m_pos.ne').1
      (by simpa [DimGroup.vol, mul_pow] using h w p)
  have x := q ![1, 2] (by simp [Width.Pos]); have y := q ![2, 1] (by simp [Width.Pos])
  have u := pos 0; have v := pos 1
  generalize Φ ![1, 0] = a, Φ ![0, 1] = b at e
  simp only [funext_iff, Fin.forall_fin_two, Pi.mul_apply, e] at x y u v ⊢
  simp at x y u v
  have s : a 0 * a 1 = 0 := by linarith
  have t : b 0 * b 1 = 0 := by linarith
  rw [mul_eq_zero] at s t
  rcases s with s | s <;> rcases t with t | t
  exacts [by linarith, ⟨.swap 0 1, by simp [s, t]⟩, ⟨1, by simp [s, t]⟩, by linarith]

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ P : Type} [Group Γ] [MulAction G P] {V : Variety K G P}
  {T : Y.Toric Γ} {v : V.Var} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)] {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} {φ : Mapped T v}
  {h : v.IsForms 𝒰 𝒜} {erg : T.Ergodic}

theorem _root_.SteinbergForms.Cover.Mapped.approx_K (φ : Mapped T v) {N} (m : N ∈ v.frames) (ψ) : HodgeMetricFramesVote.Approx Y φ.good fun y => N.K (φ.pt y) ψ := by
  simpa only [φ.emb_K (φ.generic _) m] using φ.approx (v.field_K m ψ)

theorem Pulls.exists_framed [V.Generating] (pull : Pulls φ h erg Φ) (dim : G.m + 1 = n) (all : v.frames = V.frames) (gen : Tendsto φ.pt Y.gauss.mean.ae V.generic)
    (pos : (Φ 1).Pos) : ∃ F : Framed Y V φ.pt, (∀ a, Φ (F.width a) = a) ∧ ∀ w, F.width (Φ w) = w := by
  have gen' : Tendsto φ.pt _ V.full.generic := (Variety.Ext.ofFull V).tendsto_generic.comp gen
  have vol (w : Width) (p : w.Pos) : G.vol (Φ w) = G.vol (Φ 1) * G.vol w := by
    simpa using (pull.vol_mul_le dim gen' (w := 1) (fun _ => one_pos) p).antisymm (pull.vol_mul_le dim gen' p fun _ => one_pos)
  obtain ⟨σ, e⟩ := exists_diagonal pull.mono pos vol
  generalize Φ 1 = c at *
  let width : Width →ₗ[ℝ] Width := .mulLeft ℝ (c⁻¹ ∘ σ.symm) ∘ₗ .funLeft ℝ ℝ σ.symm
  have inv a : Φ (width a) = a := funext fun k => by simp [e, width, (pos k).ne']
  have wide {D : Filling.Divisor n} (a : D.Ample) : (width (Divisor.deg D)).Pos := fun _ => mul_pos (inv_pos.2 (pos _)) (a _)
  have alg {N} (m : N ∈ V.frames) : Algebraic Y φ.pt N := fun ψ => .of_near (fun _ p => ⟨_, φ.approx_K (all ▸ m) ψ, by simp [p.le]⟩) φ.ae_le
  have close {D U M N ψ f ε} (g : G) (a : D.Ample) (d : Disjoint Y.sites U) (off : Disjoint M.sites (Y.sites ∪ U)) (e : Φ M.width = Divisor.deg D) (sub : N.sites ⊆ U)
      (alg : Algebraic Y φ.pt N) (x : V.Fits M ψ) (y : V.full.Fits N ψ) (c : Carries U (Y.frame D) M f)
      (l : exc (f (M.D N (ψ.about g))) (mixed Y φ.pt D N (ψ.about g)) ≤ ε / 2) : dist (f (M.D N (ψ.about g))) (mixed Y φ.pt D N (ψ.about g)) ≤ ε := by
    grw [dist_eq_two_mul_excess, l, c.rk_eq (Frame.D_le_left ..) (On.mono (Frame.on_D ..) (by grw [sub, Set.union_comm])),
      pull.rk_mixed_le dim gen' a (all ▸ x.mem) e g alg (off.mono_right (by gcongr)) (d.mono_right sub) x y]
    linarith
  choose M mem eq using fun (D : Filling.Divisor n) (a : D.Ample) => V.exists_frame (wide a)
  choose! Z le near frame using fun D a => exists_kernels (tests := {N | Algebraic Y φ.pt N}) (Δ := mixed Y φ.pt D) (mem D a) Y.countable (rk_frame_pos Y a)
    (Y.on_frame D) (fun _ => alg) fun U u d s k ε p => by
      obtain ⟨g, off⟩ := Site.exists_disjoint (M D a).countable (Y.countable.union u)
      have m : (M D a).move g ∈ v.frames := all ▸ V.move_mem (mem D a) g
      have e := (congrArg Φ (eq D a)).trans (inv _)
      obtain ⟨f, c, l⟩ := pull.exists_near dim gen' a m e u off.symm d s (fun t m => ⟨(k t m).1, (k t m).2.1⟩) (half_pos p)
      refine ⟨g, f, c, fun t i => ?_⟩
      obtain ⟨sub, alg, x, y⟩ := k t i
      simpa only [Cell.about_one] using close (M := (M D a).move g) (f := f) (ε := ε) 1 a d off.symm e sub alg ⟨v.subset m, x.small, x.wide⟩ y c (by simpa only [Cell.about_one] using l t i)
  classical
  refine ⟨⟨width, Y.unit * G.vol c, fun D x ψ => if D.Ample then Z D x ψ else ⊥, ⟨σ.symm, _, fun _ => inv_pos.2 (pos _), fun _ => rfl⟩,
    fun a => by rw [mul_assoc, ← vol _ (wide a), inv, rk_frame_eq dim (a · |>.le)], gen, alg, fun D x ψ => ?_, fun D x ψ => ?_,
    fun a u d => by simpa only [a, ↓reduceIte, eq] using near _ a u d, fun a p => by simpa only [a, ↓reduceIte, eq] using! frame _ a p,
    fun {_ _ _ N ψ} g a u d off e sub alg x y ε p => by
      replace e := (congrArg Φ e).trans (inv _)
      obtain ⟨f, c, l⟩ := pull.exists_near dim gen' a (all ▸ x.mem) e u off d {(N, ψ.about g)} (by simp [sub, alg]) (half_pos p)
      exact ⟨f, c, close g a d off e sub alg x y c (l (N, ψ.about g) (Finset.mem_singleton_self _))⟩⟩,
    inv, fun w => funext fun k => by simp [e, width, (pos _).ne']⟩ <;> split <;> simp [*]

end SteinbergForms.Cover.Lengths

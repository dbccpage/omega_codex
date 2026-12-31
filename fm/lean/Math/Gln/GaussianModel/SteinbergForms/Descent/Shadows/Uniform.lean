import Gln.GaussianModel.SteinbergForms.Descent.Shadows.CornerBounds

noncomputable section
namespace SteinbergForms.Descent.Shadow.Nice
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Finset Real Kernel

variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {I Λ : Type} [DecidableEq I] [Fintype I] [DecidableEq Λ] {J S₀ : Finset I} {C : CoinSiteAssignment Ω I} {w : Weight I}
  {G : Cx Ω (Finset I)} {θ ε : ℝ} {R : Set Site}

theorem exists_sites (G : Cx Ω (Finset I)) : ∃ R : Set Site, R.Countable ∧ G.In fun _ => On R :=
  (exists_on_family fun p : ℤ × Finset I => G.sub p.1 p.2).imp fun _ h => ⟨h.1, fun n S => h.2 (n, S)⟩

theorem isIn_off {Z} (g : G.In C.cls) (o : G.In fun _ => On R) (d : Disjoint Z R) : G.In (C.within (On Zᶜ)) := fun n S => ⟨g n S, On.compl (o n S) d⟩

theorem rank_turn (s : w.IsStable) (g : G.In C.cls) {r : ℝ} (z : 0 ≤ r) (ψ θ) : C.rank (w.turn r ψ) θ G = r * C.rank w (θ - ψ) G :=
  CoinSiteAssignment.rank_congr s (s.turn ψ z) g z fun S n => by simp only [CoinSiteAssignment.table, Weight.turn]; ring_nf

theorem null {D : ℕ → Datum Ω I Λ} {j} (h : Approx (fun _ => C) (fun _ => w) (fun _ => θ) D 1 J j S₀) (g : ∀ i, G.In (C.within (On (D i).Zᶜ))) :
    Null fun i n => (D i).h J (j i) S₀ n G - C.rank w (θ + n * π) G := fun ε e =>
  let ⟨δ, d, l⟩ := exists_pos_mul_lt e (C.size G)
  (h.uniform d).mono fun i h F => le_trans (by simpa [mul_comm δ] using h G (g i) F) l.le

theorem tendsto {D : ℕ → Datum Ω I Λ} (h : Approx (fun _ => C) (fun _ => w) (fun _ => θ) D 1 J 0 S₀) (g : ∀ i, G.In (C.within (On (D i).Zᶜ))) :
    Tendsto (fun i => (D i).h J 0 S₀ 0 G) atTop (𝓝 (C.rank w θ G)) := by simpa [tendsto_sub_nhds_zero_iff] using (null h g).tendsto 0

theorem approx {D : ℕ → Datum Ω I I} (h : ∀ m, (D m).Nice C w θ J S₀ m) (s : w.IsStable) (d : Disjoint S₀ J) :
    Approx (fun _ => C) (fun _ => w) (fun _ => θ) D 1 J 0 S₀ :=
  approx_of_nice h tendsto_id (fun _ => rfl) (fun _ => s) ((Finite.exists_le (w · |>.1)).imp fun _ h _ => h) d

theorem near_uniform (μ : I → ℝ) (d : Disjoint S₀ J) (M R : ℝ) (e : 0 < ε) : ∀ᶠ m in atTop, ∀ (Ω : Lin) [Tensor Ω] [Complete Ω] [IsRich Ω] (C : CoinSiteAssignment Ω I)
    (w : Weight I) (θ : ℝ) (D : Datum Ω I I) (T : Table I) (v j), C.μ = μ → w.IsStable → (∀ S, (w S).1 ≤ M) → D.Sound C id J → D.Near T v m →
    (∀ S, |T.p (vertex S)| ≤ M) → ‖pos v j‖ ≤ R →
    (∀ S (n : ℤ), C.table w (θ + n * π) S = if S \ J = S₀ then C.unit (J \ S) * T.h (n + #(J \ S)) (pos v j - ∑ k ∈ J \ S, Pi.single k 1) else 0) →
    ∀ G : Cx Ω (Finset I), G.In (C.within (On D.Zᶜ)) → ∀ F : Finset ℤ, ∑ n ∈ F, |D.h J j S₀ n G - C.rank w (θ + n * π) G| ≤ ε * C.size G := by
  by_contra h
  obtain ⟨m, t, h⟩ := exists_seq_forall_of_frequently (not_eventually.1 h)
  simp only [not_forall] at h
  choose Ω _ _ _ C w θ D T v j μ s b so ne tb r ta G g F h using h
  have a : Approx C w θ D 1 J j S₀ := ⟨fun i => by rw [μ, μ], s, ⟨M, b⟩, ⟨id, so⟩, natural_of_near ne t tb,
    ⟨R, .of_forall fun i => ((ne i).window ((norm_nonneg _).trans (r i))).2 (r i)⟩, d,
    fun S => (null_of_near (S₀ := S₀) ne t so (.of_forall r) S).congr fun i n => by simp only [ta, id, Pi.one_apply, NNReal.coe_one, one_mul]⟩
  obtain ⟨i, k⟩ := (a.uniform e).exists
  exact h i (by simpa using k _ (g i) (F i))

theorem uniform (μ : I → ℝ) (s : w.IsStable) (d : Disjoint S₀ J) (e : 0 < ε) : ∀ᶠ m in atTop, ∀ (Ω : Lin) [Tensor Ω] [Complete Ω] [IsRich Ω] (C : CoinSiteAssignment Ω I)
    (θ : ℝ) (D : Datum Ω I I), C.μ = μ → D.Nice C w θ J S₀ m →
    ∀ G : Cx Ω (Finset I), G.In (C.within (On D.Zᶜ)) → ∀ F : Finset ℤ, ∑ n ∈ F, |D.h J 0 S₀ n G - C.rank w (θ + n * π) G| ≤ ε * C.size G := by
  obtain ⟨M, b⟩ := Finite.exists_le (w · |>.1)
  filter_upwards [near_uniform μ d (max M (M / ∏ k ∈ J ∪ S₀, μ k)) 0 e] with m h Ω _ _ _ C θ D c ⟨so, _, v, T, n, o, t⟩
  have z : pos v (0 : I → ℤ) = 0 := by ext; simp [pos]
  exact h Ω C w θ D T v 0 c s (le_max_of_le_left <| b ·) so n (fun S => le_max_of_le_right (c ▸ table_le o s d b t S)) (by simp [z]) (by simpa only [z, h_vertex o])

end SteinbergForms.Descent.Shadow.Nice

import Gln.GaussianModel.RankTwo.Heights.Exponents.Defs
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.GenericDimension
import Gln.GaussianModel.RankTwo.Lift.NearModule.Ruzsa.BalancedFrameSplitting

noncomputable section
namespace RankTwoForms.Lift.Near
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Heights Points Set ValuedField
open Heights.Cuts (small)

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E} (𝓛 : Legs S j)
  {u : MainLog} {ξ μ e ε : ℝ} {N N' : E.Sub Unit} {A A' : (Fun E).Sub Unit} {T Z : Set Site}

structure Copy (u : MainLog) (N : E.Sub Unit) (A : (Fun E).Sub Unit) (F : Space 𝓛.K 𝓛.Q.P) : Prop where
  valid : F.Valid
  source : F.source = 𝓛.emb u N
  values : 𝓛.Values u A F.kernel

variable {𝓛} {F F' : Space 𝓛.K 𝓛.Q.P}

theorem isRel_mono {R} (h : F.IsRel 𝓛.Q.w R ξ μ) (l : ξ ≤ e) (p : 0 ≤ μ := by positivity) : F.IsRel 𝓛.Q.w R e μ :=
  have := h.valid.rank_pos; ⟨h.valid, h.on_sites, h.exc_le.trans (by gcongr), h.share_le.trans (by gcongr)⟩

theorem Copy.mul (h : Copy 𝓛 u N A F) (k : Copy 𝓛 u ⊤ A' F') (d : Disjoint F.sites F'.sites) : Copy 𝓛 u N (A ⊔ A') (F * F') :=
  ⟨h.valid.mul k.valid d, by simp [h.source, k.source], h.values.sup k.values⟩

theorem Copy.reduces (h : Copy 𝓛 u N A F) : 𝓛.Reduces u (sys (Fun.const E N) A) F.toSample₂ := by rw [Space.toSample₂, h.source]; exact h.values.reduces N

theorem Copy.holds (h : Copy 𝓛 u N A F) : 𝓛.Holds u (sys (Fun.const E N) A) F := ⟨h.valid, h.reduces.isLattice⟩

theorem Copy.rank (h : Copy 𝓛 u ⊤ A F) : F.rank = 1 - rk A := by simp [h.holds.rank_eq, exc]

variable (𝓛)

theorem exists_copy_on {s} (h : sys ⊤ A = Heights.prod S j s) (o : On T A) (cT : T.Countable) (cZ : Z.Countable) (i : (Z \ T).Infinite) (u) :
    ∃ F, Copy 𝓛 u ⊤ A F ∧ F.sites = T ∪ Z := by
  obtain ⟨-, a, p⟩ := Sys.over_sys.1 (h ▸ over_prod S j s)
  obtain ⟨B, b, k⟩ := 𝓛.exists_values_between u a (M := ⊥) (N := ⊤) (by simp) (by simp) cT i o (Class.bot _) (Class.top _)
  exact ⟨⟨T ∪ Z, ⊤, B, exc ⊤ A⟩, ⟨⟨cT.union cZ, Class.top _, fun z => (k z).1, fun z => by simp [exc, (k z).2.2.2], p⟩, by simp, b⟩, rfl⟩

theorem exists_rel (h : Fits S j ξ μ (sys (Fun.const E N) A)) (n : On T N) (a : On T A) :
    ∃ R ≤ N, On T R ∧ ∀ {u F}, Copy 𝓛 u N A F → T ⊆ F.sites → F.IsRel 𝓛.Q.w (𝓛.emb u R) ξ μ := by
  obtain ⟨o, Λ, p, h₁, h₂⟩ := h
  have r := (Sys.over_sys.1 o).2.2
  have m := isMinimiser (const_mem S j N) p.le A
  have on := on_minimiser (k := (surface S j).const) p.le ((Fun.const E).on n) a
  obtain ⟨R, eq⟩ : ∃ R, Fun.const E R = minimiser (surface S j).const Λ (Fun.const E N) A := (Fun.const E).range_apply.1 ((surface_const S j).le m.mem)
  rw [← eq] at m on
  rw [Sys.hull_sys, m.eq, div_le_iff₀ r, (Fun.const E).excess_hom_eq] at h₁ h₂
  replace on : On T R := by simpa using on
  refine ⟨R, by simpa using m.le, on, fun {u F} c i => ⟨c.valid, (𝓛.emb u).on (On.mono on i), ?_, ?_⟩⟩
  · rw [c.source, c.holds.rank_eq, Sys.rank_sys, (𝓛.emb u).excess_hom_eq]; linear_combination h₁ + Λ * exc_nonneg (Fun.const E R) A
  · rw [c.values.share_emb Huge.w_mem, c.holds.rank_eq, Sys.rank_sys]; exact le_of_mul_le_mul_left (by linarith [exc_nonneg N R]) p

variable {𝓛}

theorem exists_separator (seeds : 𝓛.HasSeeds) {V} (m : MeasurableSet V) (e0 : 0 < e) (p : 0 < ε) : ∀ᶠ θ in 𝓝[>] 0, ∃ D, Degrees S j (fun _ => ε) D ∧
    ∀ᶠ u in 𝓝 0, ∀ T : Set Site, T.Countable → ∃ M I, 𝓛.Holds u D M ∧ Disjoint M.sites T ∧ Full M I ∧
      M.share 𝓛.Q.w (depthOn θ (𝓛.Q.plane ⁻¹' V)) I ≤ θ * e ∧ θ * (𝓛.Q.w.prob (𝓛.Q.plane ⁻¹' V)ᶜ - e) ≤ M.share 𝓛.Q.w (fun _ => θ) I := by
  obtain ⟨G, g, s, _, h⟩ := seeds.seeded m.compl e0 0
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun i => (((continuous_const_mul (Member.degree s i)).tendsto' 0 0 (by simp)).mono_left
    nhdsWithin_le_nhds).eventually_le_const p] with θ (t : 0 < θ) l
  obtain ⟨A, J, eq, -, h⟩ := h θ t
  refine ⟨sys ⊤ A, eq ▸ (Degrees.prod _).mono fun i => Member.degree_mul.trans_le (by fin_cases i <;> simpa [t] using l _), mem_of_superset g fun u m T c => ?_⟩
  obtain ⟨B, b, r⟩ := 𝓛.exists_values u (Sys.over_sys.1 (eq ▸ over_prod S j _)).2.1
  replace h := h u m B b
  have := b.hasLim
  obtain ⟨U, cU, oJ, oB⟩ := exists_common_sites (𝓛.emb u J) B
  obtain ⟨g, d⟩ := Site.exists_disjoint cU c
  have rank : exc ⊤ A = (2 ^ s.card)⁻¹ := by simpa using congrArg Sys.rank eq
  let M : Space 𝓛.K 𝓛.Q.P := ⟨g '' U, ⊤, fun z => perm g (B z), (2 ^ s.card)⁻¹⟩
  have k : Copy 𝓛 u ⊤ (perm g A) M :=
    ⟨⟨cU.image g, Class.top _, fun z => On.image (oB z) g, fun z => by simpa [M, exc, r] using rank, by simp [M]⟩, by simp [M], b.perm g⟩
  have full : Full M (move g (lat (𝓛.emb u J) ⊔ ball θ)) :=
    ⟨⟨k.valid, by simpa [M, Space.lat] using ball_le_ball t.le, Lies.image (by sites) g⟩, by simp only [Hom.map_sup, move_ball]; within⟩
  have share (v : Weight 𝓛.Q.P) : M.share v (fun _ => θ) (move g (lat (𝓛.emb u J) ⊔ ball θ)) = θ * v fun z => 2 ^ s.card * excMod θ (𝓛.emb u J) (B z) := by
    have eq : M.vanish (fun _ => θ) = fun z => move g (sub (B z) ⊔ ball θ) := by ext z : 1; simp [M, ValuedField.vanish, Space.lat, sup_comm]
    simp (disch := exact le_sup_right) only [Space.share, Weight.lenShare, eq, len_move, len_sup_of_le, excMod, Weight.const_mul, Weight.div_const]
    simp only [M]; field_simp
  have : Bdd fun z => Vᶜ.indicator 1 (𝓛.Q.plane z) := ((Bdd.const 1).indicator Vᶜ).comp _
  refine ⟨M, _, by simpa [← sys_perm g ⊤ A] using k.holds, d.symm, full, ?_, ?_⟩
  · rw [share_depthOn full.le, share, Weight.restrict_apply]
    refine mul_le_mul_of_nonneg_left ((Weight.mono _ (fun z => ?_) ?_ ?_).trans h) t.le
    · by_cases m : 𝓛.Q.plane z ∈ V <;> simp [m, -abs_mul, le_abs_self]
    all_goals simp only [excMod_eq_excess _ _ t]; fun_prop
  · rw [share]; gcongr
    grw [← h, Weight.prob, ← Weight.map_sub]
    refine Weight.mono _ (fun z => ?_) ?_ ?_
    · exact sub_le_comm.1 ((le_abs_self _).trans_eq (abs_sub_comm ..))
    all_goals simp only [excMod_eq_excess _ _ t]; fun_prop

end RankTwoForms.Lift.Near

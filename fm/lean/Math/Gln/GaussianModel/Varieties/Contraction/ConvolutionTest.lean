import Gln.GaussianModel.Varieties.Contraction.Limit

set_option linter.unusedSectionVars false
set_option maxSynthPendingDepth 5
noncomputable section
namespace GaussianVarieties.Contract
open Filter Topology Module RamanujanBound Function Finset Local Local.Value GaussianCohomology GaussianFoundations.Laurent
open Jets (rlen kos)

variable {A Λ α : Type} [CommRing A] [IsDomain A] [IsPrincipalIdealRing A] [Algebra A Qbar] [Ring Λ] [BigLength Λ] [Fintype α] {S T : Blocks} {G : Local A}

theorem defect_map₃ {M M' σ : Type} [AddCommGroup M] [Module Λ M] [AddCommGroup M'] [Module Λ M'] [Fintype σ] [LinearOrder σ] {N : ℤ → Submodule Λ M} [∀ g, FinLen Λ (N g)]
    {x : σ → End Λ M} {y : σ → End Λ M'} {d} (a : Axes N x d) (f : M →ₗ[Λ] M') (i : ∀ g, ∀ m ∈ N g, f m = 0 → m = 0) (h : ∀ j m, f (x j m) = y j (f m)) (g) :
    koszulHomologyLength₄ (fun g => (N g).map f) y d g = koszulHomologyLength₄ N x d g := by
  have e : chains (fun g => (N g).map f) d g = (chains N d g).map (f.compLeft _) := SetLike.ext' (Set.piMap_image_univ_pi ..).symm
  have l (B : Submodule Λ _) [FinLen Λ B] (l : B ≤ chains N d g) : rlen Λ (B.map (f.compLeft _)) = rlen Λ B := by
    rw [rlen_eq_rlen_inf_ker_add_rlen_map B (f.compLeft _), Fibre.realLength_bot (A := B ⊓ _) fun c m => funext fun T => i _ _ (l m.1 T trivial) (congrFun m.2 T), zero_add]
  rw [koszulHomologyLength₄, e, ← Submodule.map_comp, show kos y ∘ₗ f.compLeft _ = f.compLeft _ ∘ₗ kos x from (LinearMap.ext (Jets.kos_comp h)).symm, Submodule.map_comp, l _ le_rfl,
    l _ (Submodule.map_le_iff_le_comap.2 fun _ => a.kos_mem), koszulHomologyLength₄]

attribute [local irreducible] Value.eval Value.map Mod.tensAct Value.sub Value.part Value.mark Layout.Kernel.value Layout.Kernel.part Layout.Kernel.δ koszulHomologyLength₄ rlen Germs.dim Germs.defect

namespace Layout
variable (X Y : Variety A) [Embedded X S] [Embedded Y T] [Jets.Base X] [Jets.Base Y] (tw : ℕ → ℤ) (c : ℕ) (C : ℕ → ℝ) {L : Layout S G} {L' : Layout T G} {z : G.O}

variable {X} in
theorem Adds.iso {μ : L.Func X} {s C ε} (t : L.Adds X μ z s C ε) {M M' : G.Mod Λ _} {N N' f} (h : L.Graded X z M N) (k : L.Graded X z M' N') (hom : M.Hom M' f) (i : Injective f)
    (e : ∀ c, (N c).map f = N' c) : |μ M N - μ M' N'| ≤ ∑ a ∈ s, (2 * C * L.degreeDefect X M' (N' ·) a + 3 * ε * rlen Λ (N' a)) := by
  have a := t.adds h k hom
  have b := t.bounded (Graded.bot (M := M))
  have := h.fin
  have z : rlen Λ (⊥ : Submodule Λ M) = 0 := Fibre.realLength_bot fun _ => id
  simp only [LinearMap.ker_eq_bot.2 i, inf_bot_eq] at a
  replace b := abs_nonpos_iff.1 (b.trans_eq (mul_eq_zero_of_right _ (sum_eq_zero fun _ _ => z)))
  rw [show μ M (fun _ => ⊥) = 0 from b, sub_zero] at a
  obtain rfl := funext e
  refine a.trans_eq (sum_congr rfl fun a _ => ?_)
  beta_reduce
  rw [degreeDefect, degreeDefect, degreeDefect, defect_map₃ (y := L.axes X M') h.axes f (fun _ _ _ => (map_eq_zero_iff f i).1) fun j => hom.smul (L.has_axis' X j), realLength_map f i, far, exc_eq_zero_of_le₂ le_rfl, koszulHomologyLength₄.eq_1 fun _ => ⊥,
    chains, Submodule.pi_univ_bot, Submodule.map_bot, Fibre.realLength_bot (A := ⊥) fun _ => id]
  ring

variable {X} in
theorem Tame.mono {W : Problem _ _ α} {M : G.Mod Λ _} {N m n a b s δ D ρ} (h : L.Tame X L' Y W z M N n a b s δ D ρ) (l : m ≤ n) : L.Tame X L' Y W z M N m a b s δ D ρ :=
  ⟨h.1, h.2, fun _ _ a b => h.3 _ _ (by omega) (by omega), fun _ _ => h.4 _ (by omega)⟩

variable {X} in
theorem forms_lift {β : Type} [Fintype β] {Q : G.Value Λ} {f} (h : Q.Linear Q f) (m : Matrix α β _) :
    (L.sec X Q).forms m ∘ₗ L.lift α X f = L.lift β X f ∘ₗ (L.sec X Q).forms m := LinearMap.ext fun s => funext fun b =>
  (form_apply ..).trans (((congrArg (Q.map _ _ _ Q f) ((L.sec X Q).form_apply (s := s) (m · b))).trans (map_sum ..)).trans (sum_congr rfl fun _ _ => h.tens ..)).symm

variable {X Y} in
theorem mark₂_zero (Q : G.Value Λ) : L'.mark Y (L.sec X Q).toValue (L.mark X Q ⊥ .zero) .zero = ⊥ := by rw [mark_bot, mark_bot]

variable {X Y} in
theorem far_sol₂ [Central z] {K K' β : Type} [Ring K] [Ring K'] [Fintype β] (f : K →+* G.Coef) (f' : K →+* K') {Q : G.Value Λ} {N a b} (h : Q.Fine z N)
    (d : ∀ {α : Type} [Fintype α], Problem (S.prod T) K' α → ℝ) {ε r : ℝ} (W : Problem _ K α) (g : Matrix α β K) (V : Problem _ K β) :
    letI P {α : Type} [Fintype α] (W : Problem _ K α) := |rlen Λ (L.sol₂ X Q N L' Y (W.map f) a b) - d (W.map f') * r| ≤ ε * r
    P W → P V → P (W ∪ .ker g) → P (W ∪ V.comap g) → far (L.sol₂ X Q N L' Y (W.map f) a b) ((L.sec₂ X Q L' Y).forms (g.map f)) (L.sol₂ X Q N L' Y (V.map f) a b) ≤
      (d (W.map f') + d (V.map f') + d (W.map f' ∪ .ker (g.map f')) - 2 * d (W.map f' ∪ (V.map f').comap (g.map f')) + 5 * ε) * r :=
  far_sol (Q := (L.sec₂ X Q L' Y).toValue) (x := fun m : (S.prod T).Mark => L'.mark Y (L.sec X Q).toValue (L.mark X Q ⊥ (m <| .inl ·)) (m <| .inr ·)) f f'
    (fine_top (fine_top h a) b) (mark₂_zero Q) d W g V

namespace Kernel

variable {X Y tw c C} in
theorem conv_ker {β : Type} [Fintype β] (K : L.Kernel X tw c C) (W : Problem _ _ α) (m : Matrix α β _) (M : G.Mod Λ _) (N a) :
    K.conv L' Y (W ∪ .ker m) M N a = (K.conv L' Y W M N a · ⊓ ((L.sec₂ X (K.value M) L' Y).forms m).ker) := funext fun _ => by
  unfold conv sols sol₂; rw [sol_ker m, inf_right_comm]; exact mark₂_zero _

theorem exists_room : ∃ t : ℕ, ∃ E > 0, ∀ p ≤ 2, |tw p| ≤ t ∧ C p ≤ E :=
  ⟨(tw 0).natAbs + (tw 1).natAbs + (tw 2).natAbs, 1 ⊔ C 0 ⊔ C 1 ⊔ C 2, by simp, fun p l => by interval_cases p <;> exact ⟨by grind, by simp⟩⟩

variable {X Y tw c C} in
theorem map_le [Central z] (K : L.Kernel X tw c C) (W : Problem _ _ α) {M : G.Mod Λ _} {N} (h : L.Sheaf X z M N) (a b : ℤ) :
    (K.sols L' Y W M N 2 a a b).map (K.d α L' Y M 1) ≤ K.conv L' Y W M N a b :=
  have ⟨_, _, _, s, _⟩ := K.split_double L' Y (.ofProblem W) h
  Submodule.map_le_iff_le_comap.2 fun q m => ⟨s.left.zero (a, a, b) m, LinearMap.congr_fun s.zero q⟩

set_option maxHeartbeats 400000 in
theorem exists_adds : ∃ (n : ℕ) (B : ℝ), 0 < B ∧ ∀ {G : Local A} {z : G.O} [Central z] {L : Layout S G} {L' : Layout T G} (K : L.Kernel X tw c C) {Λ α : Type} [Ring Λ] [BigLength Λ]
    [Fintype α] {W : Problem _ _ α} {M M' : G.Mod Λ _} {N : ℤ → Submodule Λ M} {f} {μ : L'.Func Y} {grid H ε a s δ D ρ}, L'.Adds Y μ z grid H ε → 0 ≤ H → 0 ≤ ε → M.Hom M' f →
    M.Linear M'.toValue f → letI P (M : G.Mod Λ _) N := L.Sheaf X z M N ∧ ∀ b ∈ grid, L.Tame X L' Y W z M N n a b s δ D ρ
    P M N → P M (N · ⊓ f.ker) → (P M' fun g => (N g).map f) →
      |μ _ (K.conv L' Y W M N a) - μ _ (K.conv L' Y W M (N · ⊓ f.ker) a) - μ _ (K.conv L' Y W M' (fun g => (N g).map f) a)| ≤
        #grid * (B * (H * (ρ * s + D * δ) + ε * ((D + ρ) * s))) := by
  obtain ⟨n, B, B0, conv⟩ := exists_conv X Y tw c C
  obtain ⟨t, E, E0, room⟩ := exists_room tw C
  refine ⟨n + t, 4 * B + 6 * E, by positivity, @fun G z _ L L' K Λ α _ _ _ W M M' N f μ grid H ε a s δ D ρ test H0 ε0 hom lin ⟨h₁, t₁⟩ ⟨h₂, t₂⟩ ⟨h₃, t₃⟩ => ?_⟩
  obtain ⟨u, l, part, comm⟩ := K.exists_map hom lin
  have l' : (L.sec X (K.value M)).Linear (L.sec X (K.value M')).toValue _ := l.tens
  have ker p b : K.sols L' Y W M N p a a b ⊓ (L'.lift α Y (Q := (L.sec X (K.value M)).toValue) (Q' := (L.sec X (K.value M')).toValue) ((K.value M).map _ _ _ _ u)).ker =
      K.sols L' Y W M (N · ⊓ f.ker) p a a b := (sol_inf_ker l'.hom ..).trans (by rw [top_inf_ker l.hom, (part ..).1]; rfl)
  have le p b q (m : q ∈ K.sols L' Y W M N p a a b) : _ ∈ K.sols L' Y W M' (fun g => (N g).map f) p a a b :=
    lift_mem l' m (fun _ _ => mark_map l.hom (by simp +contextual)) fun _ _ m => top_map l.hom m fun l => (part ..).2 _ (Value.mem_sub.1 m.1 l)
  have ev := L'.eval_lift (α := α) Y l'.hom
  have add := test.adds (K.graded_conv L' Y W h₁ a) (K.graded_conv L' Y W h₃ a) (L'.hom_lift Y l'.hom)
  generalize L'.lift α Y (Q := (L.sec X (K.value M)).toValue) (Q' := (L.sec X (K.value M')).toValue) _ = F at ker le ev add
  have cm p : F ∘ₗ K.d α L' Y M p = K.d α L' Y M' p ∘ₗ F := LinearMap.ext fun q => funext fun i => Tens.ext fun l => by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ev, d, d, L'.eval_lift Y (K.linear_δ M p).hom, L'.eval_lift Y (K.linear_δ M' p).hom, ev]; exact comm ..
  simp only [show ∀ b, K.conv L' Y W M N a b ⊓ F.ker = K.conv L' Y W M (N · ⊓ f.ker) a b from fun b => (inf_right_comm ..).trans (congrArg (· ⊓ _) (ker 1 b))] at add
  refine add.trans ((sum_le_card_nsmul _ _ _ fun b m => ?_).trans_eq (nsmul_eq_mul ..))
  specialize t₁ b m; specialize t₂ b m; specialize t₃ b m
  have := fun p => (K.graded_sols L' Y W h₁ p a a).fin
  have := fun p => (K.graded_sols L' Y W h₃ p a a).fin
  have ρ0 := t₁.nonneg
  have fr p (k : p ≤ 2) : far (K.sols L' Y W M N p a a b) F (K.sols L' Y W M' (fun g => (N g).map f) p a a b) ≤ 3 * ρ * (E * s) := by
    have near : |a + tw p - a| ≤ (n + t : ℕ) := by rw [add_sub_cancel_left]; have := (room p k).1; omega
    obtain ⟨x, -, st⟩ := t₁.steady _ b near (by simp; positivity)
    obtain ⟨r, m, len⟩ := K.exists_ratio (Λ := Λ) (z := z) p
    have one {M : G.Mod Λ _} {N} (h : L.Tame X L' Y W z M N (n + t) a b s δ D ρ) : |rlen Λ (K.sols L' Y W M N p a a b) - x * (r * rlen Λ (N (a + tw p)))| ≤ ρ * (E * s) :=
      (len (h.1.fine _) ▸ (st _ _ (K.fine_part (h.1.fine (a + tw p)) p)).1).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul (m.2.trans (room p k).2) (h.small _ near).1 realLength_nonneg E0.le) ρ0)
    have := (h₁.fine (a + tw p)).fin
    have x := abs_le.1 (one t₁)
    rw [rlen_eq_rlen_inf_ker_add_rlen_map (N _) f] at x
    rw [far_eq, ker, inf_eq_left.2 (show _ ≤ Submodule.comap F _ from le p b)]
    linarith only [x.1, (abs_le.1 (one t₂)).2, (abs_le.1 (one t₃)).2]
  have x : far (K.conv L' Y W M N a b) F (K.conv L' Y W M' (fun g => (N g).map f) a b) ≤ _ + (exc (K.conv L' Y W M' (fun g => (N g).map f) a b) _ + _) :=
    far_ker (A₂ := K.sols L' Y W M N 2 a a b) (B₂ := K.sols L' Y W M' (fun g => (N g).map f) 2 a a b) (cm 1) (cm 0) (K.map_le W h₁ a b)
  have a₁ := conv K (t₁.mono Y le_self_add)
  have a₂ := conv K (t₂.mono Y le_self_add)
  have a₃ := conv K (t₃.mono Y le_self_add)
  rw [Int.cast_natCast] at a₁ a₃
  have := fun a => (h₁.fine a).fin
  have s0 := realLength_nonneg.trans (t₁.small a (by simp; positivity)).1
  have δ0 := h₁.axes.nonneg.trans (t₁.small a (by simp; positivity)).2
  have D0 := Set.nonempty_Icc.1 ⟨_, (t₁.steady a b (by simp; positivity) (by simp; positivity)).choose_spec.1⟩
  grw [x, fr 1 (by simp), fr 2 le_rfl, a₁.1, a₁.2.1, a₂.2.1, a₃.1, a₃.2.1, a₃.2.2]
  rw [← sub_nonneg]; ring_nf; positivity

end Kernel
end Layout

namespace Shallow
variable {F R : Type} {X : Variety A} [Embedded X S] [Jets.Base X] [OpField F] [Algebra Qbar F] [OpField R] [Algebra Qbar R] {γ : Germs F R} {side : S.ι → Bool} {E : Factor}
  (g : Shallow X γ side E)

set_option maxHeartbeats 400000 in
theorem exists_grid_tests_conv (tw : ℕ → ℤ) (c : ℕ) (C : ℕ → ℝ) : ∃ n : ℕ, ∀ {μ : ∀ t, (g.L t).Func X} {s a m} {r : ℕ → ℝ} (K : ∀ t, (g.L t).Kernel X tw c C) {Λ : ℕ → Type}
    [∀ t, Ring (Λ t)] [∀ t, BigLength (Λ t)] {M : ∀ t, (g.v t).Mod (Λ t) _} {N : ∀ t, _}, g.Adds μ s → (∀ b ∈ insert a s, m + n ≤ b) → (∀ t, 0 < r t) →
    (∀ t, (g.L t).Sheaf X (g.v t).π (M t) (N t) ∧ ∀ d : ℤ, |d - a| ≤ n → rlen (Λ t) (N t d) ≤ r t ∧ (g.L t).degreeDefect X _ (N t) d ≤ 0) →
    ∃ grid, (∀ d ∈ grid, ∀ k, (m : ℝ) ≤ d k) ∧ g.Tests (fun t _ _ W => μ t _ ((K t).conv (g.L t) X W (M t) (N t) a) / r t) grid := by
  classical
  obtain ⟨n, B, B0, conv⟩ := Layout.Kernel.exists_conv X X tw c C
  obtain ⟨u, H, H0, room⟩ := Layout.Kernel.exists_room tw C
  obtain ⟨n₀, dv⟩ := eventually_atTop.1 ((eventually_gt_atTop 0).and (S.prod S).eventually_divides)
  refine ⟨n + u + n₀, @fun μ s a m r K Λ _ _ M N test high p h => ?_⟩
  rw [forall_mem_insert] at high
  obtain ⟨grid, big, mem⟩ : ∃ grid : Finset ((S.prod S).ι → ℝ), (∀ d ∈ grid, ∀ k, (m : ℝ) ≤ d k) ∧
      ∀ b ∈ s, ∀ a' ∈ Icc (a - (n + u)) (a + (n + u)), ∀ b' ∈ Icc (b - (n + u)) (b + (n + u)), Sum.elim a' b' ∈ grid := by
    refine ⟨s.biUnion fun b => image₂ (fun a b : ℕ => Sum.elim a b) (Icc (a - (n + u)) (a + (n + u))) (Icc (b - (n + u)) (b + (n + u))), fun d k => ?_,
      fun b m _ x _ y => mem_biUnion.2 ⟨b, m, mem_image₂_of_mem x y⟩⟩
    simp only [mem_biUnion, mem_image₂, mem_Icc] at k
    obtain ⟨b, k, x, _, y, _, rfl⟩ := k
    have := high.2 b k
    rintro (_ | _) <;> exact Nat.cast_le.2 (by omega)
  refine ⟨grid, big, test.tests_of_module_test p (M := fun t => (g.L t).sec₂ X ((K t).value (M t)) (g.L t) X) (fun t _ _ W => (K t).conv (g.L t) X W (M t) (N t) a)
    (fun t _ _ W => (K t).graded_conv _ X W (h t).1 a) (fun t _ _ _ _ W m => (K t).conv_ker W m (M t) (N t) a) grid (B + 2 * H) (fun b hb α _ V v => ?_) (by positivity)⟩
  have hi := high.2 b hb
  have D0 : 0 ≤ ∑ a ∈ grid, γ.dim (V.map g.germ) a := sum_nonneg fun _ _ => γ.dim_nonneg
  have ρ0 : 0 ≤ ∑ a ∈ grid, γ.defect (V.map g.germ) a := sum_nonneg fun _ _ => γ.defect_nonneg
  have ev η (q : 0 < η) := (g.eventually_steady X X (by simp) g.isUnitLayout_at_each_place g.isUnitLayout_at_each_place v (a := a) (b := b) (n := n + u) (D := ∑ a ∈ grid, γ.dim (V.map g.germ) a)
    (ρ := ∑ a ∈ grid, γ.defect (V.map g.germ) a + η) (fun d _ => dv d (by omega))
    fun _ x _ y => ⟨single_le_sum (f := γ.dim (V.map g.germ)) (fun _ _ => γ.dim_nonneg) (mem b hb _ x _ y),
      lt_add_of_le_of_pos (single_le_sum (f := γ.defect (V.map g.germ)) (fun _ _ => γ.defect_nonneg) (mem b hb _ x _ y)) q⟩).mono fun t st =>
      conv (K t) ⟨(h t).1, (by positivity : 0 ≤ ∑ a ∈ grid, γ.defect (V.map g.germ) a + η), fun x y (_ : |x - a| ≤ n) (_ : |y - b| ≤ n) => st x y (by omega) (by omega),
        fun d _ => (h t).2 d (by omega)⟩
  have term i (l : i ≤ 2) : ∃ d ∈ Icc (a - (n + u)) (a + (n + u)), a + tw i = d ∧ ∀ t, rlen (Λ t) ((K t).part (M t) (N t d) i) ≤ H * r t := by
    have := abs_le.1 (room i l).1
    refine ⟨(a + tw i).toNat, by rw [mem_Icc]; omega, by omega, fun t => ?_⟩
    obtain ⟨x, m, q⟩ := (K t).exists_ratio (Λ := Λ t) (z := (g.v t).π) i
    exact (q ((h t).1.fine _)).trans_le (mul_le_mul (m.2.trans (room i l).2) ((h t).2 _ (by rw [abs_le]; omega)).1 realLength_nonneg H0.le)
  have dim {α : Type} [Fintype α] {V : Problem _ g.lifts α} (v : V.Finite) {d} (m : d ∈ Icc (a - (n + u)) (a + (n + u))) :=
    g.generic₂ X X (by simp) g.isUnitLayout_at_each_place g.isUnitLayout_at_each_place v (dv d (by rw [mem_Icc] at m; omega)).1 (dv b (by omega)).1 (dv _ (by rw [mem_Icc] at m; omega)).2
  have at' {t ε c k} (x : (g.v t).Near ε c k) d i := have f := (K t).fine_part ((h t).1.fine d) i; x _ _ f.kill f.whole f.fin.1
  have := fun t {α : Type} [Fintype α] (W : Problem _ _ α) i => ((K t).graded_sols (g.L t) X W (h t).1 i a a).fin
  refine ⟨?_, .mono (a := B * ∑ a ∈ grid, γ.defect (V.map g.germ) a) (.of p B fun η q => (ev η q).mono fun t h => h.2.1.trans_eq (by ring)) (fun _ => le_rfl) (by gcongr; linarith),
    @fun β _ W x w => ?_⟩
  · obtain ⟨d, m, e, len⟩ := term 1 (by simp)
    refine .mono (a := H * γ.dim (V.map g.germ) (Sum.elim d b)) (.of p H fun η q => (dim v m η q).mono fun t k => ?_) (fun _ => realLength_mono inf_le_left)
      (mul_le_mul (by linarith) (single_le_sum (f := γ.dim (V.map g.germ)) (fun _ _ => γ.dim_nonneg) (mem b hb _ m b (by simp))) γ.dim_nonneg (by positivity))
    rw [Layout.Kernel.sols, e, ← mul_add, mul_comm H, mul_assoc]
    exact (sub_le_iff_le_add'.1 (le_of_abs_le (at' k.1 d 1))).trans ((add_mul ..).ge.trans (mul_le_mul_of_nonneg_left (len t) (add_nonneg γ.dim_nonneg q.le)))
  have fr i (l : i ≤ 2) : Below g.filter r (fun t => far ((K t).sols (g.L t) X (W.map (g.term t)) (M t) (N t) i a a b) (Value.forms _ (x.map (g.term t)))
      ((K t).sols (g.L t) X (V.map (g.term t)) (M t) (N t) i a a b)) (H * ∑ a ∈ grid, γ.gap (W.map g.germ) (x.map g.germ) (V.map g.germ) a) := by
    obtain ⟨d, m, e, len⟩ := term i l
    refine .mono (.of p (H * 5) fun η q => ?_) (fun _ => le_rfl) (mul_le_mul_of_nonneg_left 
      (single_le_sum (f := γ.gap (W.map g.germ) (x.map g.germ) (V.map g.germ)) (fun _ _ => γ.gap_nonneg ..) (mem b hb _ m b (by simp))) H0.le)
    filter_upwards [dim w m η q, dim v m η q, dim (V := W ∪ .ker x) (w.union (Set.finite_range _)) m η q, dim (V := W ∪ V.comap x) (w.union (v.image _)) m η q] with t h₁ h₂ h₃ h₄
    rw [Layout.Kernel.sols, Layout.Kernel.sols, e, mul_assoc, ← mul_add, mul_comm H, mul_assoc]
    exact (Layout.far_sol₂ (g.term t).toRingHom g.germ.toRingHom ((K t).fine_part ((h t).1.fine d) i)
      (γ.dim · (Sum.elim d b)) W x V (at' h₁.1 d i) (at' h₂.1 d i) (at' h₃.1 d i) (at' h₄.1 d i)).trans
      (mul_le_mul_of_nonneg_left (len t) (add_nonneg (γ.gap_nonneg ..) (by positivity)))
  refine ((fr 1 (by simp)).add ((Below.of (a := B * ∑ a ∈ grid, γ.defect (V.map g.germ) a) p B fun η q => (ev η q).mono fun t h => h.2.2.trans_eq (by ring)).add
    (fr 2 le_rfl))).mono (fun t => far_ker (Layout.forms_lift ((K t).linear_δ _ 1) _) (Layout.forms_lift ((K t).linear_δ _ 0) _) ((K t).map_le _ (h t).1 a b)) ?_
  have : 0 ≤ ∑ a ∈ grid, γ.gap (W.map g.germ) (x.map g.germ) (V.map g.germ) a := sum_nonneg fun _ _ => γ.gap_nonneg ..
  rw [sum_add_distrib, ← sub_nonneg]; ring_nf; positivity

end Shallow
end GaussianVarieties.Contract

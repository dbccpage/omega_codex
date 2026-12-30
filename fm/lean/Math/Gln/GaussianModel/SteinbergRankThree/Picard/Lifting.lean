import Gln.GaussianModel.SteinbergRankThree.Picard.AdicFields

namespace SteinbergRankThree.Picard
open GaussianFoundations Lin.Sub Filter Topology

variable {Ω L : Lin} [Ranked Ω] [Ranked L] {ι κ R : Type} [Finite ι] [Finite κ] [Ring R] {graph : R → Ω.Sub (Unit ⊕ Unit)} {ϖ : R}
  {idle : Set R} {𝒴 : Class Ω}

namespace Takes
omit [Ranked Ω]
variable {f : Ω.Map Unit Unit} {X Y X' Y' : Ω.Sub ι}

theorem natural (g : Mat ι κ) (x) : (g.app fun k => f (fun _ => x k) ()) = fun k => f (fun _ => g.app x k) () :=
  funext (g.app_natural (.mk' (fun x => f (fun _ => x) ()) fun _ _ => congrFun (map_add f _ _) ()) x)

theorem top : Takes f X ⊤ := fun _ _ => trivial
theorem inf (h : Takes f X Y) (k : Takes f X' Y') : Takes f (X ⊓ X') (Y ⊓ Y') := fun x m => ⟨h x m.1, k x m.2⟩
theorem map (h : Takes f X Y) (g : Mat ι κ) : Takes f (X.map g) (Y.map g) := fun _ ⟨x, m, e⟩ => ⟨_, h x m, e ▸ natural g x⟩
theorem comap (h : Takes f X Y) (g : Mat κ ι) : Takes f (X.comap g) (Y.comap g) := fun x m => by rw [Lin.Sub.mem_comap, natural]; exact h _ m

end Takes

theorem exists_test (f g : Mat ι κ) : ∃ t : Test ι, ∀ (L : Lin) [Ranked L] (X : L.Sub ι), rk (X.map f ⊔ X.map g) = ranks X t := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  refine ⟨⟨2, m, (Mat.pull e.symm).comp (f.comp (.pull (0, ·)) + g.comp (.pull (1, ·)))⟩, fun L _ X => ?_⟩
  rw [ranks, ← Lin.Sub.map_map, ← reindex_eq_map, rk_reindex]
  congr 1; ext z
  simp only [Lin.Sub.mem_sup, Lin.Sub.mem_map, Lin.Sub.mem_pi]
  constructor
  · rintro ⟨_, ⟨x, a, rfl⟩, _, ⟨y, b, rfl⟩, rfl⟩
    exact ⟨fun p => ![x, y] p.1 p.2, Fin.forall_fin_two.2 ⟨a, b⟩, by simp⟩
  · rintro ⟨x, h, rfl⟩
    exact ⟨_, ⟨_, h 0, rfl⟩, _, ⟨_, h 1, rfl⟩, by simp⟩

theorem Imitable.exists_finite (h : Imitable graph ϖ idle 𝒴) (s : Finset (Σ n, Ω.Sub (Fin n))) (t : Finset R) :
    ∃ (I : Type) (𝒰 : Ultrafilter I) (T : I → Torsion ϖ) (lift : ∀ i κ [Finite κ], Ω.Sub κ → (T i).L.Sub κ),
      (∀ a ∈ t, Tendsto (fun i => dist ((T i).act a).graph (lift i _ (graph a))) 𝒰 (𝓝 0)) ∧
      (∀ (κ) [Finite κ] (Y), ∃ X : ∀ i, (T i).L.Sub κ, (∀ i, ∀ a ∈ idle, Takes ((T i).act a) (X i) (X i)) ∧
        ((∃ a ∈ s, 𝒴 a.2 ∧ ∃ p, a.2.map p = Y) → Tendsto (fun i => dist (X i) (lift i κ Y)) 𝒰 (𝓝 0))) ∧
      ∀ {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {X Y} (f : Mat ι μ) (g : Mat κ μ), (∃ a ∈ s, ∃ p, a.2.map p = X) →
        (∃ a ∈ s, ∃ p, a.2.map p = Y) → Tendsto (fun i => rk ((lift i ι X).map f ⊔ (lift i κ Y).map g)) 𝒰 (𝓝 (rk (X.map f ⊔ Y.map g))) := by
  let J := Σ a : s, Fin a.1.1
  let A : Ω.Sub J := Lin.Sub.sigma fun a => a.1.2
  let u := {a : s // 𝒴 a.1.2}
  let β := Σ a : u, Fin a.1.1.1
  let N : Ω.Sub β := Lin.Sub.sigma fun a => a.1.1.2
  have near := h A (fun b : t => b.1) (Y := N) (𝒴.sigma fun a => a.2)
  set B := data A (fun b : t => graph b) N
  have shown {κ : Type} [Finite κ] {X : Ω.Sub κ} : (∃ a ∈ s, ∃ p, a.2.map p = X) → ∃ p, B.map p = X := fun ⟨a, m, p, e⟩ =>
    ⟨p.comp ((Mat.pull (⟨⟨a, m⟩, ·⟩ : _ → J)).comp .fst), by
      rw [← Lin.Sub.map_map, ← Lin.Sub.map_map, show B.map .fst = A from map_fst_prod .., ← e]
      exact congrArg _ (map_pull_sigma (fun a : s => a.1.2) ⟨a, m⟩)⟩
  have pick (κ : Type) [Finite κ] (X : Ω.Sub κ) : ∃ p : Mat _ κ, (∃ p, B.map p = X) → B.map p = X :=
    (em _).elim (Exists.imp fun _ e _ => e) fun n => ⟨0, fun e => (n e).elim⟩
  choose p shows using pick
  have := mem_closure_iff_comap_neBot.1 near
  let I := torsionRanks J β ϖ idle fun b : t => b.1
  choose T A' sub stable e using fun r : I => r.2
  obtain ⟨𝒰, le⟩ := Ultrafilter.exists_le (.comap (Subtype.val : I → _) (𝓝 (ranks B)))
  let B' (i) := data (A' i) (fun a : t => ((T i).act a).graph) (sub i)
  have lim {κ : Type} [Finite κ] (f g : Mat _ κ) : Tendsto (fun i => rk ((B' i).map f ⊔ (B' i).map g)) 𝒰 (𝓝 (rk (B.map f ⊔ B.map g))) := by
    obtain ⟨u, k⟩ := exists_test f g
    simp only [k, B', e]
    exact tendsto_pi_nhds.1 (tendsto_comap.mono_left le) u
  have same {κ : Type} [Finite κ] (f : Mat _ κ) {X} (x : B.map f = X) : Tendsto (fun i => dist ((B' i).map f) ((B' i).map (p κ X))) 𝒰 (𝓝 0) := by
    simpa [x, shows κ X ⟨f, x⟩, dist_eq_excess_add_excess, exc] using ((lim f (p κ X)).sub (lim (p κ X) (p κ X))).add ((lim (p κ X) f).sub (lim f f))
  refine ⟨I, 𝒰, T, fun i κ _ X => (B' i).map (p κ X), fun a m => ?_, fun κ _ Y => ?_, fun {ι κ μ _ _ _ X Y} f g x y => ?_⟩
  · convert same (X := graph a) ((Mat.pull (⟨a, m⟩, ·)).comp (Mat.fst.comp .snd)) ?_ using 3 <;> simp [← Lin.Sub.map_map, B, B', data]
  · by_cases k : ∃ a ∈ s, 𝒴 a.2 ∧ ∃ p, a.2.map p = Y
    on_goal 2 => exact ⟨fun _ => ⊤, fun _ _ _ => .top, fun e => (k e).elim⟩
    obtain ⟨q, rfl⟩ : ∃ q, N.map q = Y := have ⟨a, m, y, q, e⟩ := k
      ⟨q.comp (.pull (⟨⟨⟨a, m⟩, y⟩, ·⟩ : _ → β)), by
        rw [← Lin.Sub.map_map, ← e]; exact congrArg _ (map_pull_sigma (fun a : u => a.1.1.2) ⟨⟨a, m⟩, y⟩)⟩
    refine ⟨fun i => (sub i).map q, fun i a m => (stable i a m).map q, fun _ => ?_⟩
    convert same (X := N.map q) (q.comp (Mat.snd.comp .snd)) ?_ using 3 <;> simp [← Lin.Sub.map_map, B, B', data]
  · simpa only [← Lin.Sub.map_map, shows _ _ (shown x), shows _ _ (shown y)] using lim (f.comp (p ι X)) (g.comp (p κ Y))

theorem exists_emb (φ : ∀ (ι : Type) [Finite ι], Ω.Sub ι → L.Sub ι) (h : ∀ {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] (X Y) (f : Mat ι μ) (g : Mat κ μ),
    rk ((φ ι X).map f ⊔ (φ κ Y).map g) = rk (X.map f ⊔ Y.map g)) : ∃ e : Emb Ω L, ∀ (ι : Type) [Finite ι] (X), e X = φ ι X := by
  have image {ι κ : Type} [Finite ι] [Finite κ] (X) (f : Mat ι κ) : rk ((φ ι X).map f) = rk (X.map f) := by simpa using h X X f f
  have rank {ι : Type} [Finite ι] (X : Ω.Sub ι) : rk (φ ι X) = rk X := by simpa using image X (1 : Mat ι ι)
  have le {ι κ : Type} [Finite ι] [Finite κ] {X Y} {f : Mat ι κ} (l : .map f X ≤ Y) : (φ ι X).map f ≤ φ κ Y :=
    le_sup_left.trans (eq_of_le_of_rk_le le_sup_right (by simpa [rank, l] using (h X Y f 1).le)).ge
  have top {ι : Type} [Finite ι] : φ ι ⊤ = ⊤ := eq_of_le_of_rk_le le_top (by simp [rank])
  refine ⟨{ toFun := @φ
            map_top := top
            map_bot := rk_eq_zero.1 ((rank _).trans rk_bot)
            le_comap l := map_le_iff.1 (le (map_le_iff.2 l))
            map_map f X := (eq_of_le_of_rk_le (le le_rfl) (by rw [rank, image])).symm
            map_comap f X := eq_of_le_of_rk_le (map_le_iff.1 (le (map_le_iff.2 le_rfl))) ?_
            rk_eq := rank }, fun _ _ _ => rfl⟩
  have := h ⊤ X f 1
  simp only [Lin.Sub.map_one, top] at this
  simp [rank, rk_comap, exc, this]

theorem Imitable.nonempty_lifting (h : Imitable graph ϖ idle 𝒴) : Nonempty (Lifting graph ϖ idle 𝒴) := by
  classical
  choose I 𝒱 T lift graphs subs sums using fun k : _ × _ => h.exists_finite k.1 k.2
  obtain ⟨𝒰, late⟩ : ∃ 𝒰 : Ultrafilter (Sigma I), ∀ (f : Sigma I → ℝ) c, (∀ᶠ k in atTop, Tendsto (f ⟨k, ·⟩) (𝒱 k) (𝓝 c)) → Tendsto f 𝒰 (𝓝 c) :=
    ⟨(Ultrafilter.of atTop).bind fun k => (𝒱 k).map (Sigma.mk k), fun _ _ e _ m => Ultrafilter.of_le _ (e.mono fun _ e => e m)⟩
  have shown {κ : Type} [Finite κ] (X : Ω.Sub κ) : ∀ᶠ k : Finset (Σ n, Ω.Sub (Fin n)) × Finset R in atTop,
      ∃ a ∈ k.1, (𝒴 X → 𝒴 a.2) ∧ ∃ p, a.2.map p = X := by
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
    filter_upwards [eventually_ge_atTop ({⟨n, X.reindex e⟩}, ∅)] with k l
    exact ⟨_, l.1 (Finset.mem_singleton_self _), 𝒴.comap, .pull e.symm.symm, by rw [← reindex_eq_map]; ext; simp⟩
  obtain ⟨L, _, ⟨Λ⟩⟩ := Ultra.exists 𝒰 fun i => (T i.1 i.2).L
  obtain ⟨e, eq⟩ := exists_emb (Ω := Ω) (fun ι _ X => Λ.lim fun i => lift i.1 i.2 ι X) fun {ι κ _} _ _ _ X Y f g => by
    simpa using tendsto_nhds_unique (Λ.tendsto_rk fun i => (lift i.1 i.2 ι X).map f ⊔ (lift i.1 i.2 κ Y).map g)
      (late _ _ (((shown X).and (shown Y)).mono fun k ⟨⟨a, m, _, x⟩, b, n, _, y⟩ => sums k f g ⟨a, m, x⟩ ⟨b, n, y⟩))
  refine ⟨_, 𝒰, fun i => T i.1 i.2, L, Λ, e, fun a => ?_, fun {ι _ Y} y => ?_⟩ <;> simp only [eq, Ultra.lim_eq_iff]
  · exact late _ _ ((eventually_ge_atTop (∅, {a})).mono fun k l => graphs k a (l.2 (Finset.mem_singleton_self _)))
  choose X stable near using (subs · ι Y)
  exact ⟨fun i => X i.1 i.2, late _ _ ((shown Y).mono fun k ⟨a, m, l, x⟩ => near k ⟨a, m, l y, x⟩), fun i => stable i.1 i.2⟩

end SteinbergRankThree.Picard

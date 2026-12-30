import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.InfiniteProducts
import Gln.GaussianModel.Foundations.Integers.Main
import Gln.GaussianModel.QuaternionForms.Rings.IndependentCopies

namespace QuaternionForms.Global
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers GaussianFoundations.Galois GaussianFoundations.Limit Lin.Sub Filter Topology

namespace World
variable {Λ Λ' : Lin} {ι : Type} [Finite ι] {X Y : Λ.Sub ι}

theorem mem_graph {θ : Op Λ} {x} : x ∈ θ.graph ↔ x (.inr ()) = θ (x (.inl ())) := by
  nth_rw 1 [← Sum.elim_comp_inl_inr x]
  change θ.graph.Rel _ _ ↔ _; simp [unit_fun_eq, eq_comm]

theorem exists_unit {G} (h : Carries G X Y) : ∃ θ : Op Λ, IsUnit θ ∧ G = θ.graph := by
  obtain ⟨e, a, -⟩ := carries_iff.1 h
  let θ : Op Λ := ⟨e.toAddMonoidHom, G, fun _ _ => (a _).trans (by rw [unit_fun_eq]; exact eq_comm)⟩
  exact ⟨θ, Op.isUnit_iff_bijective.2 e.bijective, by ext; rw [a, mem_graph]; rfl⟩

theorem carries_graph {θ : Op Λ} (u : IsUnit θ) : Carries θ.graph X Y ↔ turn θ.graph X = Y := by
  rw [carries_iff, Op.turn_eq_iff u]
  refine ⟨fun ⟨f, g, e⟩ v => ?_, fun h => ⟨.ofBijective θ (Op.isUnit_iff_bijective.1 u), fun _ => mem_graph, fun v => (h v).symm⟩⟩
  have this a : θ a = f a := (g (Sum.elim (fun _ => a) fun _ => θ a)).1 (mem_graph.2 rfl)
  simp [e, this]

theorem carries_map [Ranked Λ] [Ranked Λ'] (σ : Emb Λ Λ') {G} : Carries (σ G) (σ X) (σ Y) ↔ Carries G X Y := by
  have iff {Λ : Lin} G (X Y : Λ.Sub ι) : Carries G X Y ↔ _ ∧ _ ∧ _ ∧ _ ∧ _ := ⟨fun h => ⟨h.1, h.2, h.3, h.4, h.5⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩
  rw [iff, iff]; simp [← σ.eq_iff, each, Lin.Sub.ker, -Emb.eq_iff]

end World
open World

theorem exchanges_constants (Λ : Lin) [World Λ] [HasCopies Λ] : Exchanges (constants Λ) .univ := by
  intro t _ c g R r f
  have : Nonempty (Elem Λ) := ⟨⟨(⊤ : Λ.Sub Unit)⟩⟩
  obtain ⟨X, sub⟩ := Set.countable_iff_exists_subset_range.1 c
  have near (k : ℕ) : ∃ θ : Op Λ, IsUnit θ ∧ Neutral θ.graph ∧ On Rᶜ θ.graph ∧ ∀ n < k, dist (turn θ.graph (X n).X) (perm g (X n).X) ≤ 1 / (k + 1) := by
    obtain ⟨e, G, Y, m, o, a, b, d⟩ := HasCopies.swaps g R r f (sigma fun n : Fin k => (X n).X) (1 / (k + 1)) (by positivity)
    have h := carries_iff.2 ⟨e, a, b⟩
    obtain ⟨θ, u, rfl⟩ := World.exists_unit h
    rw [← (carries_graph u).1 h, ← Op.turnEmb_apply u, Lax.map_sigma, Lax.map_sigma, dist_sigma] at d
    exact ⟨θ, u, m, o, fun n l => le_trans (by exact Finset.single_le_sum (f := fun n : Fin k => dist (turn θ.graph (X n).X) (perm g (X n).X)) (fun _ _ => dist_nonneg) (Finset.mem_univ ⟨n, l⟩)) d.le⟩
  choose θ u m o d using near
  obtain ⟨Λ', _, ⟨W⟩⟩ := HasLimits.out (hyperfilter ℕ) (fun _ => Λ) (fun _ => 1) Nat.hyperfilter_le_atTop (by simp)
  obtain ⟨φ, k, -, lim⟩ := W.exists_ext
  obtain ⟨S, s, l⟩ := exists_lies θ
  obtain ⟨H, h⟩ := W.exists_lim_of_on (X := fun n => (θ n).graph) s (fun n => Op.lies_iff.1 (l.of fun _ e => congrFun e n))
    (.of_ht_le (C := 0) (.of_forall fun n => ⟨(m n).1, by simp [(m n).2]⟩))
  have carries n : Carries H (φ (X n).X) (φ (perm g (X n).X)) := by
    have y := W.to_congr (lim (perm g (X n).X)) ((squeeze_zero' (.of_forall fun _ => dist_nonneg) ((eventually_gt_atTop n).mono fun k => d k n)
      tendsto_one_div_add_atTop_nhds_zero_nat).mono_left W.le_atTop)
    have s k := (carries_graph (X := (X n).X) (u k)).2 rfl
    have eq {ι : Type} [Finite ι] {X Y} {A B : Λ'.Sub ι} (x : W.To X A) (y : W.To Y B) (e : ∀ n, X n = Y n) := (x.congr (.of_forall e)).unique y
    exact ⟨eq (h.map _) W.to_top (s · |>.1), eq (h.map _) W.to_top (s · |>.2), eq (h.inf (W.to_bot.comap _)) W.to_bot (s · |>.3),
      eq (h.inf (W.to_bot.comap _)) W.to_bot (s · |>.4),
      eq (.inf (.inter fun _ => h.comap _) ((lim _).comap _)) (.inf (.inter fun _ => h.comap _) (y.comap _)) (s · |>.5)⟩
  have := φ.neBot_copies k (W.hasSwaps_neutral fun _ => HasCopies.swaps)
  obtain ⟨c, dom, fix⟩ := ((φ.eventually_dom H).and (eventually_countable_forall.2 fun n => (φ.eventually_dom (φ (X n).X)).and (φ.eventually_fix (X n).X))).exists
  let F : SubField Λ' := ⟨c.dom, c.closed, c.dom_perm⟩
  have back n : Carries (c H) (X n).X (perm g (X n).X) := by
    obtain ⟨G, rfl⟩ := F.exists_incl dom
    obtain ⟨Y, e⟩ := F.exists_incl (fix n).1
    have := (carries_map (PartialFieldEmb.toSitedFieldEmbedding (N := F) ⟨c.emb, c.map_perm⟩).toEmb).2
      ((carries_map F.incl.toEmb (G := G) (X := Y) (Y := perm g Y)).1 (by simpa [e, φ.map_perm] using carries n))
    rwa [SitedFieldEmbedding.map_perm, PartialFieldEmb.toFEmb_apply _ Y, e, (fix n).2] at this
  obtain ⟨τ, v, eq⟩ := World.exists_unit (back 0)
  refine ⟨τ, eq ▸ c.neutral dom (W.strict_le ⟨_, h, m⟩), v, Op.lies_iff.2 (eq ▸ ?_), fun _ k => let ⟨n, e⟩ := sub k; e ▸ (carries_graph v).1 (eq ▸ back n)⟩
  obtain ⟨G, rfl⟩ := F.exists_incl dom
  exact (PartialFieldEmb.toSitedFieldEmbedding (N := F) ⟨c.emb, c.map_perm⟩).on_iff.2 (F.incl.on_iff.1 (W.on_of_to h o))

end QuaternionForms.Global

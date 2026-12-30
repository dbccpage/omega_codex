import Gln.GaussianModel.RankTwo.Descent.DirectImage.Closure.GeneralSubspace
import Gln.GaussianModel.RankTwo.Descent.DirectImage.Closure.FormulaApproximation
import Gln.GaussianModel.RankTwo.Descent.DirectImage.Closure.SiteTransport
import Gln.GaussianModel.RankTwo.Descent.Defs
import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.CostMonotonicity

noncomputable section
namespace RankTwoForms.Descent.Image
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Filter Topology Equiv

section
variable {L : Lin} [Tensor L] {k : SubField L} {N N' A A' : L.Sub Unit} {δ ε : ℝ}

theorem rankModulo_le_add_of_dist_le (d : dist N N' + dist A A' ≤ δ) : exc N A ≤ exc N' A' + δ := by
  linarith [excess_triangle₄ N N' A, excess_triangle₄ N' A' A, excess_le_dist₂ N N', excess_le_dist₂ A' A, dist_comm A A']

theorem covers_of_near [Complete L] (r : k.Rich) (n : k N) (n' : k N') (d : dist N N' + dist A A' ≤ δ) (p : 0 < exc N A) (p' : 0 < exc N' A')
    (s : 2 * δ ≤ ε * exc N' A') : Sys.Covers k ε (sys N A) (sys N' A') := by
  refine covers_of_unnormalizedHull_le (F := ⊤) (F' := ⊤) (c := δ) (Sys.over_sys.2 ⟨n, trivial, p⟩) (Sys.over_sys.2 ⟨n', trivial, p'⟩)
    (by simpa using rankModulo_le_add_of_dist_le d) (d.trans' (by positivity)) (by rw [Sys.rank_sys]; linarith) fun M m Λ l => ?_
  obtain ⟨C, c, -, -, e, b⟩ := r.exists_compl_in (le_baseConstantPart n) n'
  have small := Sys.raw_le_mul_rank (X := sys C A' * M) (Sys.source_mem_mul (Sys.source_mem_sys.2 c) m.source) l
  grw [Sys.rank_mul, Sys.rank_sys, excess_le_rk₂, b, excess_le_dist₂, dist_comm] at small
  · have move := Sys.mul_le_add_inf n m.source l A' A
    have pos := m.pos
    grw [(excess_mono₃ (inf_le_right : N ⊓ A ≤ A) le_rfl).trans (excess_le_dist₂ A A')] at move
    grw [← d]
    linarith [Change.preHull_mul_submodular (k := k) l N A' C A' M, Sys.unnormalised_nonneg (X := sys (N ⊓ C) (A' ⊓ A') * M) (k := k) l,
      Sys.unnormalizedHull_mul_mono (k := k) l (e.ge.trans (sup_le_sup_right inf_le_left C)) (sup_idem A').le M]
  all_goals exact m.pos.le

end

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} {F K : Coeff S} {σ : F.Hom K} {Y : Presented K.k S} (I : Y.Imitation σ) {J U : K.k.Sub Unit}

theorem exprOff_perm (h : Y.linear K.f J) {v : Perm Site} {i} (x : ∀ s ∈ Y.sites, v s = I.g i s) (o : On (v '' Y.sites ∪ I.Tᶜ) (perm v J)) :
    exprOff K.f I.T (fun p : ℕ × ℕ => perm (I.g p.1) (Y.rel p.2)) (perm v J) := by
  set D := exprOff K.f I.T fun p : ℕ × ℕ => perm (I.g p.1) (Y.rel p.2)
  let C : Class K.k :=
    { Mem X := ∀ᶠ W in Site.large, ∀ u : Perm Site, (∀ s ∈ Y.sites, u s = I.g i s) → (∀ s ∈ W \ Y.sites, u s ∉ I.T) → D (perm u X)
      top := by simp
      inf a b := by filter_upwards [a, b] with W a b u x y; rw [Hom.map_inf]; exact D.inf (a u x y) (b u x y)
      map a := a.mono fun W a u x y => by rw [Hom.map_map]; exact D.map (a u x y)
      comap a := a.mono fun W a u x y => by rw [Hom.map_comap]; exact D.comap (a u x y) }
  have : Y.linear K.f ≤ C := by
    refine Class.adjoin_le.2 ⟨fun ι _ X ⟨c, o⟩ => (eventually_on X).mono fun W w u _ y =>
      Class.le_adjoin _ _ ⟨SubField.perm_mem _ u c, on_perm.2 (On.mono (On.inter w o) y)⟩, ?_⟩
    rintro (_ | ⟨n, γ, fix⟩)
    · exact I.source ▸ C.top
    refine (Site.eventually_subset (I.countable.1.image γ)).mono fun W w u x y => ?_
    obtain ⟨v, p, q⟩ := Site.exists_glue₂ I.countable.2 I.countable.1 1 (u * γ) I.disjoint.symm <| Set.disjoint_right.2 <| Set.forall_mem_image.2 fun s m => by
      simpa using y (γ s) ⟨w ⟨s, m, rfl⟩, fun e => I.copies.disjoint.notMem_of_mem_left m (γ.injective (fix _ e) ▸ e)⟩
    have : D (perm v (perm (I.g i) (Y.rel n))) := Class.adjoin_self _ (fun p : (ℕ × ℕ) × {g : Perm Site // ∀ s ∈ I.T, g s = s} => perm p.2.1 (perm (I.g p.1.1) (Y.rel p.1.2))) ((i, n), ⟨v, p⟩)
    convert this using 1
    simp only [Option.elim, ← perm_mul]
    refine On.congr (I.on n) fun s m => m.elim (fun m => ?_) fun m => ?_
    · simp [I.copies.fix i s m, q s m]
    · simp [fix s m, x s m, p _ (I.subset i ⟨s, m, rfl⟩)]
  obtain ⟨W, c, h, s, w⟩ := Site.exists_large <| Eventually.and (this h) <| (Site.eventually_subset Y.countable).and (eventually_on J)
  rw [on_perm, Set.preimage_union, v.preimage_image] at o
  obtain ⟨u, p, q⟩ := exists_extend_off (R := W ∩ (Y.sites ∪ v ⁻¹' I.Tᶜ)) (T := W \ (Y.sites ∪ v ⁻¹' I.Tᶜ)) (c.mono Set.inter_subset_left) (c.mono Set.sdiff_subset)
    I.countable.2 (Set.disjoint_sdiff_right.mono_left Set.inter_subset_right) v
  refine On.congr (On.inter w o) p ▸ h u (fun a m => (p a ⟨s m, .inl m⟩).trans (x a m)) fun a m => ?_
  by_cases n : a ∈ Y.sites ∪ v ⁻¹' I.Tᶜ
  exacts [p a ⟨m.1, n⟩ ▸ n.resolve_left m.2, q.notMem_of_mem_right ⟨a, ⟨m.1, n⟩, rfl⟩]

include I in
theorem exists_imitable {R ε δ N A Q} (h : Y.linear K.f J) (good : Labelled Y K.f R J ε U) (c : S.const N) (n : On R N) (a : On R A)
    (e : sys (Fun.const _ U ⊓ fn S K.f N) (fn S K.f A ⊔ Fun.const _ (U ⊓ J)) = Q) (pos : 0 < Q.rank) (small : 12 * ε ≤ δ * Q.rank) (l : δ ≤ 1) :
    ∃ X, Imitable σ X ∧ Sys.Covers K.surf.V.const δ X Q ∧ Sys.Covers K.surf.V.const δ Q X := by
  obtain ⟨g, r, y, Φ, G, Θ, copies, oJ, ⟨kΦ, oΦ⟩, ⟨kG, oG⟩, p, off, d₁, d₂⟩ := good
  obtain ⟨N, rfl⟩ : ∃ N', S.const.incl N' = N := ⟨_, S.const.incl_toLin c⟩
  replace n := K.f.on (S.const.incl.on_iff.1 n)
  have apart : Disjoint R (⋃ i, g i '' Y.sites) := Set.disjoint_iUnion_right.2 copies.shared
  obtain ⟨J', eJ⟩ : ∃ J', (overLabel Φ fun i => perm (g (y i)) J) = J' := ⟨_, rfl⟩
  rw [eJ] at d₂
  rw [show Fun.const _ U ⊓ fn S K.f (S.const.incl N) = Fun.const _ (U ⊓ K.f N) by simp [fn], sup_comm] at e
  subst e
  rw [Sys.rank_sys] at pos small
  have q : IsPacking (Fun.const _ Θ) := isPacking_iff_iso.2 (by simpa using (isPacking_iff_iso.1 p).hom (Fun.const K.k).toHom)
  have turns : Sys.Turns (Fun.const K.k).range (sys (Fun.const _ (G ⊓ K.f N)) (Fun.const _ (G ⊓ J') ⊔ fn S K.f A))
      (sys (Fun.const _ (turn Θ G ⊓ K.f N)) (Fun.const _ (turn Θ G ⊓ turn Θ J') ⊔ fn S K.f A)) := by
    refine ⟨_, _, _, ⟨Θ, trivial, rfl⟩, q, rfl, congrArg₂ sys ?_ ?_⟩
    · rw [← Galois.map_turn, ← turnEmb_apply p, Hom.map_inf, turnEmb_of_indep p (On.indep_compl n off), turnEmb_apply]
    · rw [← turnEmb_apply q, Hom.map_sup, turnEmb_of_indep q (On.indep_compl ((Fun.map K.f).on (S.toFun.on a)) ((Fun.const _).on off)), turnEmb_apply,
        ← Galois.map_turn, ← turnEmb_apply p, (turnEmb p).map_inf, turnEmb_apply, turnEmb_apply]
  have near : dist (Fun.const _ (U ⊓ K.f N)) (Fun.const _ (turn Θ G ⊓ K.f N)) +
      dist (Fun.const _ (U ⊓ J) ⊔ fn S K.f A) (Fun.const _ (turn Θ G ⊓ turn Θ J') ⊔ fn S K.f A) ≤ 3 * ε := by
    grw [dist_sup_sup, Emb.dist_eq, Emb.dist_eq, dist_inf_inf, dist_inf_inf, dist_self, dist_self, dist_comm U, dist_comm J]; linarith
  have big := rankModulo_le_add_of_dist_le near
  have pos' : 0 < exc (Fun.const _ (turn Θ G ⊓ K.f N)) (Fun.const _ (turn Θ G ⊓ turn Θ J') ⊔ fn S K.f A) := by nlinarith
  have rich := (Fun.const K.k).rich_range
  have e0 : 0 ≤ ε := dist_nonneg.trans d₁
  have d0 : 0 ≤ δ := by nlinarith
  rw [Surf.const_eq]
  refine ⟨_, ?_, ((turns_covers turns).trans (covers_of_near (δ := 3 * ε) rich ⟨_, trivial, rfl⟩ ⟨_, trivial, rfl⟩ (by simpa only [dist_comm] using near) pos' pos (by linarith))).mono (zero_add δ).le,
    ((covers_of_near rich ⟨_, trivial, rfl⟩ ⟨_, trivial, rfl⟩ near pos pos' (by nlinarith)).trans (turns_covers (turns_symm turns))).mono (add_zero δ).le⟩
  replace pos := (Sys.over_sys.1 (turns_over (turns_symm turns) le_top (Sys.over_sys.2 ⟨⟨_, trivial, rfl⟩, trivial, pos'⟩))).2.2
  obtain ⟨W, cW, wG, wΦ, wN, wA, wJ⟩ := Site.exists_large <| (eventually_on G).and <| (eventually_on Φ).and <| (eventually_on (K.f N)).and <|
    (eventually_on A).and (eventually_countable_forall.2 fun i => eventually_on (perm (g i) J))
  obtain ⟨v, -, conj⟩ := (copies.mono (Set.empty_subset _) le_rfl).exists_conj (I.copies.mono (Set.empty_subset _) le_rfl) Set.countable_empty Y.countable
  obtain ⟨u, same, new⟩ := exists_extend_off (T := W \ ⋃ i, g i '' Y.sites) (Set.countable_iUnion fun i => Y.countable.image (g i)) (cW.mono Set.sdiff_subset)
    I.countable.2 Set.disjoint_sdiff_right v
  have out (s) (m : s ∈ W \ ⋃ i, g i '' Y.sites) : u s ∈ I.Tᶜ := new.notMem_of_mem_right ⟨s, m, rfl⟩
  have away {L : Lin} [Sited L] {ι : Type} [Finite ι] {X : L.Sub ι} (w : On W X) (o : On (⋃ i, g i '' Y.sites)ᶜ X) : On I.Tᶜ (perm u X) :=
    on_perm.2 (On.mono (On.inter w o) out)
  have := imitable_of_covers (N := perm u (G ⊓ K.f N)) (J := perm u (G ⊓ J')) I.covers I.countable.2 (SubField.perm_mem _ u (Class.inf _ kG ⟨N, trivial, rfl⟩))
    (away (Class.inf _ wG wN) (Class.inf _ oG (On.compl n apart.symm))) ?_ (away wA (On.compl a apart.symm))
  · simp only [fn, SitedFieldEmbedding.map_perm, ← Hom.map_sup, sys_perm, Emb.excess_hom_eq] at this; exact this pos
  rw [Hom.map_inf, ← eJ, overLabel, Hom.map_pack, Hom.map_packAlong, map_kernels]
  refine Class.inf _ (Class.le_adjoin _ _ ⟨SubField.perm_mem _ u kG, away wG oG⟩) (mem_overLabel (Class.le_adjoin _ _ ⟨SubField.perm_mem _ u kΦ, away wΦ oΦ⟩) fun i => ?_)
  rw [← perm_mul]
  refine exprOff_perm I h (i := y i) (fun s m => (same _ (Set.mem_iUnion.2 ⟨_, s, m, rfl⟩)).trans (conj _ s (.inr m))) ?_
  rw [perm_mul, on_perm]
  exact On.mono (On.inter (wJ _) (oJ _)) fun s m => m.2.imp (fun ⟨a, m, e⟩ => ⟨a, m, congrArg u e⟩) fun n => out s ⟨m.1, n⟩

end RankTwoForms.Descent.Image

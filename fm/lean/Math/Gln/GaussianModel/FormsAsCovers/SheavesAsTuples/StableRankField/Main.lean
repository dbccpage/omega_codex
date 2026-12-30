import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.GradedStableRanks
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.GradingRepresentation

noncomputable section

namespace FormsAsCovers.Tuples
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] {M : Mod k} {j : SitedFieldEmbedding k L} {P : L.Sub Unit} {η : ℝ}

open Stab in
theorem Stab.exists_list (n N : ℕ) : ∃ en : ℕ → Hid, Injective en ∧ (Finset.range (block n N).card).image en = block n N := by
  let e := (block n N).equivFin.symm
  have out (i : ℕ) (x : block n N) : x.1 ≠ (N + 1 + i, false, 0) := fun h => by have := h ▸ x.2; simp [block] at this; omega
  have inj : Injective fun i => if h : i < (block n N).card then (e ⟨i, h⟩).1 else (N + 1 + i, false, 0) := fun a b h => by
    dsimp only at h; split_ifs at h; exacts [by simpa using h, (out _ _ h).elim, (out _ _ h.symm).elim, by simpa using h]
  exact ⟨_, inj, Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 (by simp +contextual)) (by simp [Finset.card_image_of_injective _ inj])⟩

theorem Stab.complete_fibres {R α β : Type} [Ring R] [Fintype α] [Fintype β] [DecidableEq β] {w : α → R} (h : CompleteOrthogonalIdempotents w) (f : α → β) :
    CompleteOrthogonalIdempotents fun s => ∑ p with f p = s, w p :=
  ⟨⟨fun _ => h.isIdempotentElem_sum, fun s t n => (Finset.sum_mul ..).trans
    (Finset.sum_eq_zero fun p m => h.mul_sum_of_notMem (by simp_all))⟩, (Finset.sum_fiberwise ..).trans h.complete⟩

namespace Stab

theorem complete_prod {R α : Type} [OpField R] [Fintype α] {e : α → R} (h : CompleteOrthogonalIdempotents e) (N : ℕ) (s : Site) :
    CompleteOrthogonalIdempotents fun p : α × Fin (N + 1) => con (e p.1) * lab R p.2 s := by
  classical
  refine ⟨OrthogonalIdempotents.iff_mul_eq.2 fun p q => ?_, by
    simp [Fintype.sum_prod_type, ← Finset.mul_sum, (completeOrthogonalIdempotents_label ..).complete, ← map_sum, h.complete]⟩
  rw [(apart_zone (lies_zone_labelIdempotent p.2 s) (lies_con (Nominal.lies (e q.1)))).commute.mul_mul_mul_comm, ← map_mul, h.mul_eq, (completeOrthogonalIdempotents_label ..).mul_eq]
  by_cases a : p.1 = q.1 <;> by_cases b : p.2 = q.2 <;> simp [Prod.ext_iff, a, b]

theorem Hidden.register_const {R : Type} [OpField R] (Z : Hidden R) (x N) : (Z.register.const x).1 N = con x := Z.const_apply

theorem rank_congr {M' : Mod k} (e : M.ring = M'.ring) (P f) : M.rank j P f = M'.rank j P f := by rw [Mod.rank, Mod.rank, e]

theorem exists_congr_grading {A B : Subring (Op k)} (e : A = B) (G : Grading (up j '' A) P) :
    ∃ G' : Grading (up j '' B) P, G'.total = G.total ∧ G'.gr = G.gr := by subst e; exact ⟨G, rfl, rfl⟩

theorem exists_stage [RamanujanBound.IsHard k] (ι : Type) [Fintype ι] (pos : 0 < η) : ∃ n : ℕ, ∀ (Z : Hidden (Op k)) (C : ℕ → Mod k) (Q : ℕ → L.Sub Unit),
    (∀ N, (C N).IsSub j (Q N)) → (∀ N, rk (Q N) ≠ 0) → (∀ N, Z.A ≤ (C N).ring) → (∀ N x, Z.r N x = (C N).rank j (Q N) x / rk (Q N)) →
    ∀ y : ι → Fin n → ℕ → Op k, (∀ x c v, y x c v ∈ Z.A) → (∀ x c v, Lies (zone {h ∈ first | h.1 = v} ∅ ∅) (y x c v)) → ∀ s,
      ∃ (side : Fin n → Bool) (e : Bool → Fin n → Op k) (N : ℕ), (∀ b, CompleteOrthogonalIdempotents (e b)) ∧ (∀ b a, side a ≠ b → e b a = 0) ∧
        ∀ᶠ G in fine (C N) j (Q N), NearIso (η * rk G.1.1) G.2.total G.2.total
          (fun x => G.2.gr (up j (∑ p : Fin n × Fin (N + 1), con (e true p.1) * lab (Op k) p.2 s * y x p.1 p.2)))
          fun x => G.2.gr (up j (∑ p : Fin n × Fin (N + 1), con (e false p.1) * lab (Op k) p.2 s * y x p.1 p.2)) := by
  refine (exists_near k ι pos).imp fun n rel Z C Q sub ne le r y nat lies s => ?_
  have this (x c) : ∃ u : Z.B, u ∈ Z.register.ops {s} ∧ ∀ N, u.1 N = ∑ v : Fin (N + 1), lab (Op k) v s * y x c v :=
    have m := Hidden.letter_mem (nat x c) (lies x c) s; ⟨⟨_, Hidden.ops_mono (Set.subset_univ _) m⟩, m, fun _ => rfl⟩
  choose u mem val using this
  obtain ⟨l, ev⟩ : ∃ l : Filter (Σ N, Graded (C N) j (Q N)), ∀ {p : _ → Prop}, (∀ᶠ i in l, p i) ↔ ∀ᶠ N in hyperfilter ℕ, ∀ᶠ G in fine .., p ⟨N, G⟩ :=
    ⟨(hyperfilter ℕ).1.bind fun N => (fine ..).map (Sigma.mk N), eventually_bind⟩
  have := fun N => fine_neBot (sub N)
  have : l.NeBot := ⟨fun e => (ev.1 (eventually_false_iff_eq_bot.2 e)).exists.choose_spec.exists.choose_spec⟩
  have fact (N) (G : Graded (C N) j (Q N)) : Fact (G.1.1 ≠ ⊥) := ⟨rk_eq_zero.not.1 (G.1.2.trans_ne (ne N))⟩
  obtain ⟨φ, app⟩ : ∃ φ : ℕ → Z.B →+* Op L, ∀ N b, φ N b = up j (b.1 N) :=
    ⟨fun N => ((up j).toRingHom.comp (Pi.evalRingHom _ N)).comp (Subring.subtype _), fun _ _ => rfl⟩
  have inside (N b) : φ N b ∈ up j '' (C N).ring := ⟨_, le N (Hidden.mem_A b N), (app ..).symm⟩
  obtain ⟨side, e, orth, zero, near⟩ := rel Z.register (Set.countable_singleton s) u mem l
    (N := fun i => corner i.2.1.1) (fun i => rep i.2.2 (φ i.1) (inside i.1)) fun b => tendsto_nhds.2 fun U op m => ev.2 <|
      ((Hidden.tendsto_rank b).eventually_mem (op.mem_nhds m)).mono fun N m =>
        (((tendsto_fine (le N (Hidden.mem_A b N))).div_const _).eventually_mem (op.mem_nhds (r .. ▸ m))).mono fun G m => by
          change ‖rep G.2 _ _ b‖ ∈ U; rw [norm_rep, G.1.2, app]; exact m
  obtain ⟨N, near⟩ := (ev.1 near).exists
  have eq (b x) : φ N (∑ c, Z.register.const (e b c) * u x c) = up j (∑ p : Fin n × Fin (N + 1), con (e b p.1) * lab (Op k) p.2 s * y x p.1 p.2) := by
    simp only [Fintype.sum_prod_type, mul_assoc, ← Finset.mul_sum, ← val]
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [map_mul, map_mul, app, app, Hidden.register_const]
  exact ⟨side, e, N, orth, zero, near.mono fun G h => by simpa only [eq] using nearIso_of_near G.2 (φ N) (inside N) h⟩

end Stab

open Stab in
theorem Mod.IsSub.exists_relation [RamanujanBound.IsHard k] (h : M.IsSub j P) (ne : P ≠ ⊥) {ι : Type} [Fintype ι] {a : ι → Op k} (m : ∀ x, a x ∈ M.ring)
    (o : ∀ x, Lies M.sites (a x)) (pos : 0 < η) :
    ∃ (g : ℕ → Laurent.Sym) (n : ℕ) (side : ℕ → Bool) (e : Bool → Fin n → Op k) (F : Finset (Op k)) (δ : ℝ),
      Pairwise (Disjoint on fun s => g s '' M.sites) ∧ (∀ b, CompleteOrthogonalIdempotents (e b)) ∧ (∀ b s, Lies (M.pow g n).sitesᶜ (e b s)) ∧
      (∀ b (s : Fin n), side s ≠ b → e b s = 0) ∧ (∀ f ∈ F, f ∈ (M.pow g n).ring) ∧ 0 < δ ∧
      ∀ {Q : L.Sub Unit} (G : Grading (up j '' (M.pow g n).ring) Q), rk Q = rk P ^ n →
        (∀ f ∈ F, |‖G.gr (up j f)‖ - (M.pow g n).rank j (product g (fun _ => P) n) f| ≤ δ) →
        NearIso (η * rk Q) G.total G.total (fun x => G.gr (up j (∑ s, e true s * g s • a x))) fun x => G.gr (up j (∑ s, e false s * g s • a x)) := by
  obtain ⟨n, rel⟩ := exists_stage (j := j) ι pos
  obtain ⟨s₀⟩ : Nonempty Site := inferInstance
  have nat (x b) : cp M b • a x ∈ natural M := Subring.mem_iInf.2 fun c => by
    obtain rfl | n := eq_or_ne b c
    exacts [by simp [m], Mod.mem_of_lies _ (((o x).image _).mono (disjoint_copy_image_sites n).subset_compl_right)]
  obtain ⟨side, e, N, orth, zero, near⟩ := rel (hidden h ne n) (fun N => copies M (block n N)) (fun N => power M P (block n N))
    (fun _ => isSub_power h _) (fun _ => by rw [rk_power h]; exact pow_ne_zero _ (rk_eq_zero.not.2 ne)) (fun _ _ m => natural_le m _) (fun _ _ => rfl)
    (fun x c v => cp M (v, false, c) • a x) (fun x c v => nat x (v, false, c)) (fun x _ _ => ((o x).image _).mono (copy_image_sites_subset_zone ⟨rfl, rfl⟩)) s₀
  obtain ⟨F, sub, δ, small, near⟩ := exists_of_fine near
  obtain ⟨en, inj, im⟩ := exists_list n N
  have onto (b) (m : b ∈ block n N) : ∃ s : Fin (block n N).card, en s = b := by
    obtain ⟨s, m, e⟩ := Finset.mem_image.1 (im.ge m); exact ⟨⟨s, Finset.mem_range.1 m⟩, e⟩
  have into (s : Fin (block n N).card) : en s ∈ block n N := im.le (Finset.mem_image_of_mem _ (Finset.mem_range.2 s.2))
  have ring : (M.pow (fun s => cp M (en s)) (block n N).card).ring = (copies M (block n N)).ring := Subring.ext fun x =>
    Subring.mem_iInf.trans (.trans ⟨fun h b m => (onto b m).elim fun s e => e ▸ h s, fun h s => h _ (into s)⟩ mem_copies.symm)
  have prod : product (fun s => cp M (en s)) (fun _ => P) (block n N).card = power M P (block n N) :=
    (Finset.inf_image _ en fun b => perm (cp M b) P).symm.trans (congrArg (power M P) im)
  choose idx eq using fun p : Fin n × Fin (N + 1) => onto (p.2, false, p.1) (by simp [block, p.2.is_le])
  refine ⟨fun s => cp M (en s), _, fun s => if h : (en s).2.2 < n then side ⟨_, h⟩ else true, _, F, δ, fun _ _ n => disjoint_copy_image_sites (inj.ne n),
    fun b => complete_fibres (complete_prod (orth b) N s₀) idx, fun b s => (lying (Op k) _).sum_mem fun p _ => ?_, fun b s n => Finset.sum_eq_zero fun p m => ?_,
    ring ▸ sub, small, fun {Q} G r d => ?_⟩
  · exact (lies_off (M := M) ((lying _ _).mul_mem (widen (lies_con (Nominal.lies _))) (widen (lies_zone_labelIdempotent ..))) (block n N)).mono
      (compl_le_compl (Set.iUnion_mono' fun s => ⟨⟨_, into s⟩, le_rfl⟩))
  · rw [zero b p.1 (by simpa [← (Finset.mem_filter.1 m).2, eq] using n)]; simp
  have sum (b x) : ∑ s, (∑ p with idx p = s, con (e b p.1) * lab (Op k) p.2 s₀) * cp M (en s) • a x =
      ∑ p : Fin n × Fin (N + 1), con (e b p.1) * lab (Op k) p.2 s₀ * cp M (p.2, false, p.1) • a x := by
    simp only [Finset.sum_mul]; rw [← Finset.sum_fiberwise _ idx]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p m => by rw [← (Finset.mem_filter.1 m).2, eq]
  simp only [prod, rank_congr ring] at d
  obtain ⟨G', p, q⟩ := exists_congr_grading ring G
  simp only [sum, ← p, ← q] at d ⊢
  exact near ⟨⟨Q, r.trans (rk_power h).symm⟩, G'⟩ d

end FormsAsCovers.Tuples

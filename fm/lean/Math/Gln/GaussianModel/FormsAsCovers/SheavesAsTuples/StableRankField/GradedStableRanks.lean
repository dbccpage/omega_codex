import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRankField.SequenceSubring
import Gln.GaussianModel.FormsAsCovers.SheavesAsTuples.StableRanks.KernelCokernelIndependence

noncomputable section

namespace FormsAsCovers.Tuples.Stab
open GaussianFoundations GaussianFoundations.Laurent Lin.Sub Filter Topology Function
open GaussianFoundations.Galois (SitedFieldEmbedding)

variable {k L : Lin} [Tensor k] [Complete k] [Products k] [Tensor L] [Complete L] [Products L] (M : Mod k) (j : SitedFieldEmbedding k L) (P : L.Sub Unit)

abbrev Graded := Σ Q : {Q : L.Sub Unit // rk Q = rk P}, Grading (up j '' M.ring) Q.1

def fine : Filter (Graded M j P) := .comap (fun G (f : M.ring) => ‖G.2.gr (up j f)‖) (𝓝 fun f => M.rank j P f)

variable {M j P}

theorem tendsto_fine {f} (m : f ∈ M.ring) : Tendsto (fun G => ‖G.2.gr (up j f)‖) (fine M j P) (𝓝 (M.rank j P f)) :=
  tendsto_pi_nhds.1 (tendsto_comap (f := fun (G : Graded M j P) (f : M.ring) => ‖G.2.gr (up j f)‖)) ⟨f, m⟩

theorem exists_of_fine {p : Graded M j P → Prop} (h : ∀ᶠ G in fine M j P, p G) :
    ∃ F : Finset (Op k), (∀ f ∈ F, f ∈ M.ring) ∧ ∃ δ > 0, ∀ G : Graded M j P, (∀ f ∈ F, |‖G.2.gr (up j f)‖ - M.rank j P f| ≤ δ) → p G := by
  classical
  rw [fine, nhds_pi] at h
  obtain ⟨s, m, sub⟩ := h
  obtain ⟨F, t, m, l⟩ := Filter.mem_pi'.1 m
  obtain ⟨δ, h, pos⟩ := (((F.eventually_all.2 fun f _ => eventually_closedBall_subset (m f)).filter_mono
    (nhdsWithin_le_nhds (s := .Ioi 0))).and self_mem_nhdsWithin).exists
  exact ⟨F.image (↑), Finset.forall_mem_image.2 fun f _ => f.2, δ, pos, fun G d => sub (l fun f m => h f m (d _ (Finset.mem_image_of_mem _ m)))⟩

theorem fine_neBot (h : M.IsSub j P) : (fine M j P).NeBot := ⟨fun e => by
  obtain ⟨F, m, δ, pos, n⟩ := exists_of_fine (eventually_false_iff_eq_bot.2 e)
  obtain ⟨G, -, -, d⟩ := h.exists_fine m pos Set.countable_empty
  exact n ⟨⟨P, rfl⟩, G⟩ d⟩

theorem rank_split (h : M.IsSub j P) {x z} (a : x ∈ M.ring) (b : z ∈ M.ring) (i : IsIdempotentElem z) (c : Commute x z) :
    M.rank j P x = M.rank j P (x * z) + M.rank j P (x * (1 - z)) := by
  have := fine_neBot h
  have p := mul_mem a b; have q := mul_mem a (sub_mem (one_mem _) b)
  refine tendsto_nhds_unique (tendsto_fine a) (((tendsto_fine p).add (tendsto_fine q)).congr fun G => ?_)
  have mul {x y} (a : x ∈ M.ring) (b : y ∈ M.ring) : G.2.gr (up j x) * G.2.gr (up j y) = G.2.gr (up j (x * y)) := by
    rw [map_mul, G.2.gr_mul ⟨_, a, rfl⟩ ⟨_, b, rfl⟩]
  rw [← rank_add_of_blocks ((mul b p).trans (by rw [c.symm.left_comm, i.eq])) ((mul b q).trans (by simp [c.symm.left_comm, i.mul_one_sub_self]))
    ((mul p b).trans (by rw [mul_assoc, i.eq])) ((mul q b).trans (by simp [mul_assoc, i.one_sub_mul_self])), ← G.2.gr_add, ← map_add, ← mul_add]
  simp

theorem rank_bound (h : M.IsSub j P) {x z} (a : x ∈ M.ring) (b : z ∈ M.ring) : 0 ≤ M.rank j P (x * z) ∧ M.rank j P (x * z) ≤ M.rank j P z :=
  have := fine_neBot h
  ⟨ge_of_tendsto' (tendsto_fine (mul_mem a b)) fun _ => norm_nonneg _, le_of_tendsto_of_tendsto' (tendsto_fine (mul_mem a b)) (tendsto_fine b) fun G => by
    rw [map_mul, G.2.gr_mul ⟨_, a, rfl⟩ ⟨_, b, rfl⟩]; exact rank_mul_le_right ..⟩

variable (M P)

theorem exists_sym_eq_code_inl (h : Hid) : ∃ g : Laurent.Sym, ∀ s ∈ M.sites, g s = code (.inl h, s) := Site.exists_extend M.countable fun _ _ _ _ => by simp

def cp (h : Hid) : Laurent.Sym := (exists_sym_eq_code_inl M h).choose

def copies (H : Finset Hid) : Mod k := .prod fun h : H => M.copy (cp M h)

def power (H : Finset Hid) : L.Sub Unit := H.inf fun h => perm (cp M h) P

def natural : Subring (Op k) := ⨅ h, (M.copy (cp M h)).ring

variable {M P} {H : Finset Hid} {x y : Op k} {g : Laurent.Sym} {a b : Hid}

theorem cp_apply_eq_code_inl {s} (m : s ∈ M.sites) : cp M a s = code (.inl a, s) := (exists_sym_eq_code_inl M a).choose_spec s m
theorem copy_image_sites_subset_zone {K S T} (m : a ∈ K) : cp M a '' M.sites ⊆ zone K S T := by rintro _ ⟨s, n, rfl⟩; simpa [cp_apply_eq_code_inl n]

theorem disjoint_copy_image_sites (n : a ≠ b) : Disjoint (cp M a '' M.sites) (cp M b '' M.sites) :=
  Set.disjoint_image_image fun _ p _ q => by simp [cp_apply_eq_code_inl p, cp_apply_eq_code_inl q, n]

theorem mem_copies : x ∈ (copies M H).ring ↔ ∀ h ∈ H, x ∈ (M.copy (cp M h)).ring := Subring.mem_iInf.trans Subtype.forall
theorem natural_le (m : x ∈ natural M) (H) : x ∈ (copies M H).ring := mem_copies.2 fun h _ => Subring.mem_iInf.1 m h
theorem sites_subset {K S T} (m : ∀ h ∈ H, h ∈ K) : (copies M H).sites ⊆ zone K S T := Set.iUnion_subset fun h => copy_image_sites_subset_zone (m _ h.2)

theorem lies_off (l : Lies (zone ∅ .univ .univ) x) (H) : Lies (copies M H).sitesᶜ x :=
  l.mono (Set.subset_compl_comm.1 (zone_compl ▸ sites_subset (by simp)))

theorem move_mem (e : ∀ s, g (code (.inl a, s)) = code (.inl b, s)) (m : x ∈ (M.copy (cp M a)).ring) : g • x ∈ (M.copy (cp M b)).ring := by
  simpa [mul_smul] using Mod.copy_mem (Mod.mem_copy.1 m) (g := (cp M b)⁻¹ * (g * cp M a)) fun s m =>
    Equiv.Perm.inv_eq_iff_eq.2 (by simp [cp_apply_eq_code_inl m, e])

section
variable (h : M.IsSub j P)
include h

theorem isSub_power (H) : (copies M H).IsSub j (power M P H) :=
  ⟨Class.finsetInf _ fun i m => On.mono (h.copy (cp M i)).lies (Set.subset_iUnion_of_subset ⟨i, m⟩ le_rfl),
    fun a => .finsetInf fun i m => (h.copy _).keeps (mem_copies.1 a i m)⟩

theorem rk_power : rk (power M P H) = rk P ^ H.card := by
  induction H using Finset.induction with
  | empty => simp [power]
  | insert a H n e =>
    rw [Finset.card_insert_of_notMem n, pow_succ', ← e, power, Finset.inf_insert, Indep.rk_inf ⟨_, On.image h.lies (cp M a),
      Class.finsetInf _ fun i m => On.mono (On.image h.lies _) (disjoint_copy_image_sites (ne_of_mem_of_not_mem m n)).subset_compl_right⟩]
    simp [power]

theorem rank_flips {p} (c : ∀ a, flipHidden p a ∈ H ↔ a ∈ H) (m : x ∈ natural M) :
    (copies M H).rank j (power M P H) (flips p • x) = (copies M H).rank j (power M P H) x := by
  have e (a) : perm (flips p) (perm (cp M a) P) = perm (cp M (flipHidden p a)) P := by
    obtain ⟨T, s, -, f⟩ := h.lies
    simpa [← perm_mul] using congrArg (perm (cp M (flipHidden p a)) ·) (f ((cp M (flipHidden p a))⁻¹ * (flips p * cp M a)) fun t m =>
      Equiv.Perm.inv_eq_iff_eq.2 (by simp [cp_apply_eq_code_inl (s m)]))
  have a : perm (flips p) (power M P H) = power M P H := eq_of_forall_le_iff fun X => by
    simp only [power, Hom.map_finsetInf, e, Finset.le_inf_iff]; exact (flipHidden p).forall_congr fun a => by rw [c]
  have b : ((copies M H).copy (flips p)).ring = (copies M H).ring := Subring.ext fun y => by
    rw [Mod.mem_copy, mem_copies, mem_copies]
    exact (flipHidden p).forall_congr fun a => imp_congr (c a).symm
      ⟨fun m => by simpa only [smul_inv_smul] using move_mem (g := flips p) (fun _ => flips_code_inl) m, move_mem fun _ => Equiv.Perm.inv_eq_iff_eq.2 (by simp)⟩
  rw [← (isSub_power h H).rank_copy (natural_le m H) (flips p), a, Mod.rank, Mod.rank, b]

theorem rank_rules {S T} (m : x ∈ natural M) (n : y ∈ natural M) (l : Lies (zone first S T) x) (l' : Lies (zone first S T)ᶜ y) (ne : P ≠ ⊥) :
    let r x := (copies M H).rank j (power M P H) x / rk (power M P H)
    r (x * y) = r x * r y ∧ ∀ E : MatrixUnits Bool (Op k), (∀ i j, Lies (zone ∅ .univ .univ) (E.e i j) ∧ E.e i j ⫫ x ∧ E.e i j ⫫ y) →
      ∀ b, r (E.e false false * x + E.e b (!b) * y) = (r x + r y - r x * r y) / 2 := by
  classical
  obtain ⟨A, B, rfl, a, b⟩ : ∃ A B, A ∪ B = H ∧ (∀ a ∈ A, a ∈ first) ∧ ∀ b ∈ B, b ∈ firstᶜ :=
    ⟨_, _, H.filter_union_filter_not_eq (· ∈ first), by simp, by simp⟩
  have e : (copies M (A ∪ B)).ring = (copies M A).ring ⊓ (copies M B).ring := by
    ext; simp only [Subring.mem_inf, mem_copies, Finset.mem_union, or_imp, forall_and]
  have s : _ ⊆ zone first S T := sites_subset (M := M) a
  have s' : _ ⊆ (zone first S T)ᶜ := (sites_subset (M := M) b).trans zone_compl.ge
  have p := isSub_power h A; have q := isSub_power h B
  replace m := natural_le m A; replace n := natural_le n B
  have rx := p.rank_inf q e (s.trans (Set.subset_compl_comm.1 s')) m (l.mono (Set.subset_compl_comm.1 s'))
  have ry := q.rank_inf p (e.trans (inf_comm ..)) (s'.trans (compl_le_compl s)) n (l'.mono (compl_le_compl s))
  have z (H) : rk (power M P H) ≠ 0 := by simp [-rk_eq_zero, rk_power h, rk_eq_zero.not.2 ne]
  have prod : rk (power M P (A ∪ B)) = rk (power M P A) * rk (power M P B) := by
    simp only [rk_power h, Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun i m n => b i n (a i m)), pow_add]
  have := z A; have := z B
  rw [inf_comm] at ry; rw [prod, show power M P (A ∪ B) = power M P A ⊓ power M P B from Finset.inf_union]
  simp only [rx, ry]
  refine ⟨by rw [p.rank_mul q e s s' m n l l']; field_simp, fun E o i => ?_⟩
  have both := p.rank_col_and_row q e s s' m n l l' E.mul E.sum
    (fun i j => Set.compl_union .. ▸ (lies_off (o i j).1 A).inter (lies_off (o i j).1 B)) (fun i j => (o i j).2.1) fun i j => (o i j).2.2
  cases i <;> simp only [Bool.not_true, Bool.not_false, both.1, both.2] <;> field_simp

end

def block (n N : ℕ) : Finset Hid := .range (N + 1) ×ˢ .univ ×ˢ .range n

def hidden (h : M.IsSub j P) (ne : P ≠ ⊥) (n : ℕ) : Hidden (Op k) where
  A := natural M
  r N x := (copies M (block n N)).rank j (power M P (block n N)) x / rk (power M P (block n N))
  stage N := {
    mem l := Subring.mem_iInf.2 fun a => mem_copies.1 (Mod.mem_of_lies _ (lies_off l {a})) a (by simp)
    flips_mem p _ m := Subring.mem_iInf.2 ((flipHidden p).surjective.forall.2 fun a => move_mem (fun _ => flips_code_inl) (Subring.mem_iInf.1 m a))
    flips_eq p _ m := by rw [rank_flips h (by simp [block, flipHidden_apply]) m]
    split a b i c := by rw [rank_split (isSub_power h _) (natural_le a _) (natural_le b _) i c, add_div]
    bound a b := (rank_bound (isSub_power h _) (natural_le a _) (natural_le b _)).imp (div_nonneg · (rk_nonneg _)) (div_le_div_of_nonneg_right · (rk_nonneg _))
    const l := by rw [(isSub_power h _).rank_const (lies_off l _), rk_power h, mul_div_cancel_right₀ _ (pow_ne_zero _ (rk_eq_zero.not.2 ne))] }
  mv_mem _ _ m := Subring.mem_iInf.2 fun a => move_mem (fun _ => mv_code_inl) (Subring.mem_iInf.1 m a)
  mul _ _ _ _ _ a b l l' := (rank_rules h a b l l' ne).1
  line _ _ _ _ _ E a b l l' := (rank_rules h a b l l' ne).2 E

end FormsAsCovers.Tuples.Stab

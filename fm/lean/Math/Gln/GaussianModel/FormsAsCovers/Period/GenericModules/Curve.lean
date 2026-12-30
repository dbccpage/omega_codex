import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Jets
import Gln.GaussianModel.FormsAsCovers.Period.GenericModules.Basic
import Gln.GaussianModel.Foundations.Laurent.RichFields.Basic

noncomputable section
namespace FormsAsCovers.Period.Pieces
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.Rules (Thin mass)

section
variable {L L' : Lin} {P : Class L} {x u : Op L} {Q Q' : L.Sub Unit}

theorem exists_opMap (φ : PHom P L') : ∃ F : opsOf P →+* Op L', ∀ a, (F a).graph = φ a.1.graph := by
  have m (a : opsOf P) : P a.1.graph := a.2
  choose F h using fun a : opsOf P => (Op.exists_graph (Γ := φ a.1.graph)).2 <| by
    rw [← φ.map_map _ (m a), ← φ.map_comap _ (m a)]; simp
  refine ⟨.mk' ⟨⟨F, ?_⟩, fun a b => ?_⟩ fun a b => ?_, h⟩ <;> apply Op.graph_inj.1
  · simp [h, Op.graph_one]
  · simp [h, Op.graph_mul, m]
  · have k := P.relProd (m a) (m b)
    simp only [MonoidHom.coe_mk, OneHom.coe_mk, h, Subring.coe_add, Op.graph_add]
    rw [φ.map_relComp P.relOfMat (P.relComp k P.relOfMat), φ.map_relComp k P.relOfMat]; simp [m]

def opMap (φ : PHom P L') : opsOf P →+* Op L' := (exists_opMap φ).choose

@[simp] theorem graph_opMap (φ : PHom P L') (a) : (opMap φ a).graph = φ a.1.graph := (exists_opMap φ).choose_spec a

variable [Ranked L]

theorem rk_graph_inf_le {Y} (h : ∀ v ∈ Y, x (v (.inl ())) = v (.inr ()) → (fun _ => v (.inl ())) ∈ Q) : rk (x.graph ⊓ Y) ≤ rk Q := by
  rw [← rk_map_eq (f := .fst)]
  · exact rk_mono (Lin.Sub.map_le_iff.2 fun v m => by simpa using h v m.2 (mem_graph.1 m.1))
  · intro v m e
    have : v (.inl ()) = 0 := by simpa using congrFun e ()
    ext (_ | _) <;> [exact this; exact (mem_graph.1 m.1).symm.trans (by simp [this])]

theorem keeps_of_rk (h : rk (x.graph ⊓ Q.pow _) = rk Q) : Keeps x Q :=
  img_le_iff.2 <| inf_eq_left.1 <| eq_of_le_of_rk_le inf_le_left <| h.ge.trans <| rk_graph_inf_le fun v m e =>
    ⟨mem_pow.1 m _, mem_pre.2 (e ▸ mem_pow.1 m _)⟩

theorem exc_img_sub_le_exc_graph (h : rk (x.graph ⊓ Q.pow _) = rk Q) (k : Keeps u Q') :
    exc (img (x - u) Q) Q' ≤ exc (x.graph ⊓ Q.pow _) (u.graph ⊔ Q'.pow _) := by
  refine (excess_mono₃ le_rfl ((gc_img (x - u)).l_u_le Q')).trans ((excess_image_le₃ ..).trans ?_)
  rw [excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, h, inf_assoc]
  refine sub_le_sub_left (rk_graph_inf_le (Q := Q ⊓ pre (x - u) Q') (Y := Q.pow _ ⊓ (u.graph ⊔ Q'.pow _)) fun v m e => ⟨mem_pow.1 m.1 _, mem_pre.2 ?_⟩) _
  obtain ⟨a, g, b, n, rfl⟩ := Lin.Sub.mem_sup.1 m.2
  convert sub_mem (mem_pow.1 n (.inr ())) (keeps_iff.1 k _ (mem_pow.1 n (.inl ()))) using 1
  ext; rw [Op.sub_apply, e]; simp [mem_graph.1 g]

end

theorem exists_separating {L : Lin} [World L] {Z : Flow} {C : Rules.Square L Z} (F : Rules.Factor C) {σ z : Z} (n : σ ≠ z) :
    ∃ a : Op L, C.Alg a.graph ∧ C.tr σ a.range ≠ C.tr z a.range := by
  have d := dist_pos.2 n
  obtain ⟨δ, p, small⟩ := Thin.mass_le Z (half_pos F.width_pos)
  obtain ⟨α, t, pos⟩ := Rules.exists_thin (Z := Z) (lt_min p (div_pos d three_pos))
  replace small := small _ α (t.mono (by simp))
  have l : mass α ≤ F.width := by linarith
  have bot := F.K_inf_T_eq_bot t.1 l le_rfl
  have r := F.rk_K t.1
  rw [max_eq_left (by linarith)] at r
  obtain ⟨a, i, range, ker⟩ := Op.exists_proj <| IsCompl.of_eq bot <| F.eq_of_le le_top <| by
    have := rk_sup_add_inf (F.K α) (F.T (mass α))
    rw [bot, rk_bot, add_zero] at this; simp [this, mul_add, r, F.rk_T l, pos.le]
  refine ⟨a, ?_, fun e => ?_⟩
  · rw [show a.graph = a.range.comap .snd ⊓ a.ker.comap (.fst - .snd) by
      ext v; simp only [Lin.Sub.mem_inf, Lin.Sub.mem_comap, Op.mem_range_idem i, mem_graph]; simp [sub_eq_zero]
      have := Op.idem_apply (a := v (.inl ())) i; grind, range, ker]
    exact Class.inf _ (Class.comap _ (F.alg_K _)) (Class.comap _ (C.const_alg (F.const_T _)))
  · have u := t.shift σ; have v := t.shift z
    rw [range, F.tr_K t.1, F.tr_K t.1] at e
    have sum : Z.shift σ α + Z.shift z α = Z.shift σ α ⊔ Z.shift z α := funext fun x => by
      by_cases h : Z.shift σ α x = 0; · simp [h, v.1.1 x]
      by_cases k : Z.shift z α x = 0; · simp [k, u.1.1 x]
      have h := u.near h; have k := v.near k
      simp at h k; linarith [dist_triangle_left σ z x]
    have := F.rk_K (u.1.add v.1)
    rw [Rules.mass_add u.1 v.1, sum, F.K_sup u.1 v.1, e, inf_idem, F.rk_K v.1, Rules.mass_shift, Rules.mass_shift,
      max_eq_left (by linarith), max_eq_left (by linarith)] at this
    linarith

variable {L : Lin} [World L] [Sheaves L] [Places L] [RegularDivisors L] {Z : Flow} {c : Curve L Z} [MovingDivisors c] [Graphs c] {φ : Z → ℝ}

theorem exists_framedBand_eq_smul (c : Curve L Z) (p : IsProfile φ) (k : Continuous φ) (pos : 0 < mass φ) : ∃ b : Band c, ∃ t ≥ (1 : ℝ), b.ψ = t • φ := by
  obtain ⟨f, e, -⟩ := Rules.exists_frame c (Nat.ceil_pos.2 pos) Set.countable_empty
  obtain ⟨u, i, o⟩ := Site.exists_new ℕ (c.σ.countable.union f.countable)
  exact ⟨⟨f, (f.k / mass φ) • φ, ((Rules.IsOpenProfile.of_continuous p k).smul (by positivity)).profile, k.const_smul _, by simp [pos.ne'], ⟨u, i⟩, o⟩,
    _, (one_le_div pos).2 (e ▸ Nat.le_ceil _), rfl⟩

namespace Band
variable (b : Band c)

abbrev Fun : Subring (Op L) := opsOf (c.Alg ⊓ On (.range b.spare))

theorem le_off : c.Alg ⊓ On (.range b.spare) ≤ Off b.toFrame := fun _ _ _ h => ⟨h.1, On.mono h.2 (Set.range_subset_iff.2 b.spare_notMem_sites)⟩

def slow : b.Fun →+* Op L := opMap (b.jets.toPHom.restrict fun _ _ _ h => b.closure_good (b.le_off h))

def fast (σ : Z) : b.Fun →+* Op L := opMap ((c.tr σ).toPHom.restrict fun _ _ _ h => h.1)

theorem graph_slow (a) : (b.slow a).graph = b.jets a.1.graph := graph_opMap ..
theorem graph_fast (σ a) : (b.fast σ a).graph = c.tr σ a.1.graph := graph_opMap ..

theorem slow_const {a : b.Fun} (k : c.C a.1.graph) : b.slow a = a := Op.graph_inj.1 ((b.graph_slow a).trans (b.jets_const k (b.le_off a.2).2))

theorem norm_slow (a : b.Fun) : ‖b.slow a‖ = ‖a.1‖ := by
  have h := b.closure_good (b.le_off a.2)
  rw [← Op.rk_range, Op.range, graph_slow, ← b.jets.map_map _ h, b.jets.rk_eq (Class.map _ h)]; rfl

theorem rk_slow (p : IsProfile φ) (l : φ ≤ b.ψ) (a) : rk ((b.slow a).graph ⊓ (b.K φ).pow _) = rk (b.K φ) := by
  rw [graph_slow, b.rk_jets_inf (b.le_off a.2) p l, Op.rk_graph, one_mul]

theorem lies_fast (σ a) : Lies (.range b.spare) (b.fast σ a) := Op.lies_iff.2 (b.graph_fast σ a ▸ c.on_tr σ a.2.2)

theorem lies_slow (a) : Lies (b.sites ∪ .range b.spare) (b.slow a) :=
  ⟨_, subset_rfl, (c.σ.countable.union b.countable).union (Set.countable_range _), fun g h => Op.graph_inj.1 <| by
    rw [Op.graph_smul, graph_slow, b.perm_jets (b.le_off a.2) fun s m => h s (.inl m), On.fixed a.2.2 fun s m => h s (.inr m)]⟩

variable [PurePlaces c] [GraphHeights c] [GraphBoxes c]

theorem fast_injective {σ z : Z} (h : ∀ a, b.fast σ a = b.fast z a) : σ = z := by_contra fun n => by
  obtain ⟨a, (m : c.Alg a.graph), (n : c.tr σ a.range ≠ c.tr z a.range)⟩ := exists_separating b.factor n
  obtain ⟨S, k, o⟩ := exists_on a.graph
  have := k.to_subtype
  obtain ⟨u, i⟩ := exists_injective_nat S
  obtain ⟨g, e⟩ := Site.exists_perm (u := Subtype.val) (v := b.spare ∘ u) fun x y => by simp [i.eq_iff, Subtype.ext_iff]
  have := congrArg Op.graph <| h ⟨g • a, show (c.Alg ⊓ On (.range b.spare)) _ from Op.graph_smul (x := a) g ▸
    ⟨Constants.ample_algebraic.1.perm g m, On.mono (On.image o g) (Set.image_subset_iff.2 fun s m => ⟨_, (e ⟨s, m⟩).symm⟩)⟩⟩
  simp only [graph_fast, Op.graph_smul, c.tr_perm, Emb.eq_iff] at this
  exact n (by rw [Op.range, (c.tr σ).map_map _ m, this, (c.tr z).map_map _ m])

def box {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] (j : Galois.SitedFieldEmbedding L Ω) : Box Ω Z b.Fun :=
  have lies {S} {x : Op L} (l : Lies S x) : Lies S (Op.mapHom j.toHom x) := l.of fun g e => Op.graph_inj.1 <| by
    simpa using congrArg (fun x : Op L => j x.graph) e
  have d : Disjoint b.sites (.range b.spare) := Set.disjoint_right.2 (Set.forall_mem_range.2 b.spare_notMem_sites)
  { ψ := b.ψ
    profile := b.profile
    continuous := b.continuous
    pos := b.mass_eq ▸ b.pos
    sites := b.sites
    spare := .range b.spare
    countable := (c.σ.countable.union b.countable).union (Set.countable_range _)
    disjoint := d
    K φ := j (b.K φ)
    on_K φ := (b.on_pack (c.on_K _ φ)).imp fun T h => ⟨h.1, h.2.1, fun g e => by simpa [-Hom.map_pack, Rules.Frame.K] using congrArg (j ·) (h.2.2 g e)⟩
    K_sup p q := (congrArg (j ·) (b.factor.K_sup p q)).trans (j.map_inf ..)
    rk_K p l := by rw [j.rk_eq, b.mass_eq, b.rk_K p l]
    slow a := Op.mapHom j.toHom (b.slow a)
    lies_slow a := lies (b.lies_slow a)
    keeps p l a := (keeps_of_rk (b.rk_slow p l a)).map j.toHom
    fast σ a := Op.mapHom j.toHom (b.fast σ a)
    lies_fast σ a := lies (b.lies_fast σ a)
    continuous_fast a := Metric.continuous_iff'.2 fun σ ε pos => (Metric.continuous_iff'.1 (c.continuous_tr a.1.graph) σ ε pos).mono fun z h => by
      rw [← graph_fast, ← graph_fast, Op.dist_graph] at h
      rw [dist_eq_norm, ← map_sub, ← Op.rk_range, Op.mapHom_apply, Op.range_map, j.rk_eq, Op.rk_range]; linarith
    injective σ z h := b.fast_injective fun a => by simpa using congrArg Op.graph (congrFun h a)
    values a ε pos := (b.near_jets (b.le_off a.2) ε pos).imp fun δ h => ⟨h.1, fun σ φ χ l => by
      rw [← map_sub, Op.mapHom_apply, img_map, j.excess_hom_eq]
      refine (exc_img_sub_le_exc_graph (b.rk_slow l.left l.le' a) (keeps_of_lies (b.on_pack (c.on_K ..)) ((b.lies_fast σ a).mono d.subset_compl_left))).trans ?_
      rw [graph_slow, graph_fast]; exact h.2 l⟩ }

end Band
end FormsAsCovers.Period.Pieces

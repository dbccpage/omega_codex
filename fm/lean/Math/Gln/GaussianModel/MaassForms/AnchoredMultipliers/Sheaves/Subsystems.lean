import Gln.GaussianModel.MaassForms.AnchoredMultipliers.Sheaves.Defs
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.SiteRelations

noncomputable section
namespace Maass.Anchored
open GaussianFoundations GaussianFoundations.Galois Lin.Sub

variable {Ω : Lin} [Tensor Ω] {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ] {k : SubField Ω} {B R C Z : Ω.Sub Unit} {A A' : Ω.Sub ι}
  {q q' ε δ : ℝ} {S T : Set Site}

theorem graph_perm (g) (f : Ω.Map ι κ) : ((perm g).onMap f).graph = perm g f.graph := by simp

theorem apply_mem_pow {f : Ω.Map ι κ} (i : Indep f.graph B) {x} (m : x ∈ B.pow ι) : f x ∈ B.pow κ := by
  have : x ∈ (f.graph ⊓ B.pow _).map .fst := by rw [map_inf_pow i]; simpa using m
  obtain ⟨y, r⟩ := mem_map_fst.1 this
  obtain ⟨e, b⟩ := rel_inf.1 r
  rw [Lin.Map.rel_graph.1 e]; exact mem_pow.2 fun a => mem_pow.1 b (.inr a)

theorem preimage_sup_pow {f : Ω.Map ι κ} {Y : Ω.Sub κ} (i : Indep f.graph B) (j : Indep Y B) : f.preimage (Y ⊔ B.pow κ) = f.preimage Y ⊔ B.pow ι := by
  refine le_antisymm (fun x m => ?_) (sup_le (f.preimage_mono le_sup_left) fun x m =>
    Lin.Map.mem_preimage.2 (le_sup_right (a := Y) (apply_mem_pow i m)))
  obtain ⟨y, hy, b, hb, e⟩ := mem_sup.1 (Lin.Map.mem_preimage.1 m)
  have : Sum.elim x y ∈ Y.comap .snd ⊓ f.graph ⊔ B.pow _ := by
    rw [inf_sup_pow (by sites) i]
    exact ⟨mem_sup.2 ⟨_, by simpa using hy, 0, zero_mem _, add_zero _⟩, mem_sup.2 ⟨Sum.elim x (f x), Lin.Map.rel_graph.2 rfl, Sum.elim 0 (-b),
      mem_pow.2 (Sum.forall.2 ⟨by simp, mem_pow.1 (neg_mem hb)⟩), by ext (_ | _) <;> simp [← e]⟩⟩
  obtain ⟨a, ha, c, hc, e⟩ := mem_sup.1 this
  exact mem_sup.2 ⟨_, mem_map.2 ⟨a, ha, rfl⟩, fun i => c (.inl i), mem_pow.2 fun _ => mem_pow.1 hc _, by ext i; simpa using congr($e (.inl i))⟩

theorem preimage_pow {f : Ω.Map ι κ} (i : Indep f.graph B) : f.preimage (B.pow κ) = f.ker ⊔ B.pow ι := by
  simpa using preimage_sup_pow i (Y := ⊥) .bot_left

theorem inf_preimage_pow {f : Ω.Map ι κ} (i : Indep f.graph B) (j : Indep A B) (e : A ⊓ f.ker = ⊥) : A ⊓ f.preimage (B.pow κ) = A ⊓ B.pow ι := by
  rw [preimage_pow i]
  refine le_antisymm (le_inf inf_le_left ?_) (inf_le_inf_left _ le_sup_right)
  have := inf_sup_pow (X' := f.ker) j (by unfold Lin.Map.ker; sites)
  rw [e, bot_sup_eq] at this
  exact (inf_le_inf_right _ le_sup_left).trans this.ge

theorem preimage_inf_range {L : Lin} {f : L.Map ι κ} {Q : L.Sub κ} (l : f.range ≤ Q) (Y) : f.preimage (Q ⊓ Y) = f.preimage Y := by
  rw [f.preimage_inf, top_unique (Lin.Map.image_le_iff.1 l), top_inf_eq]

@[simp] theorem pow_one_copy {L : Lin} (B : L.Sub Unit) : B.pow Unit = B := by ext; rw [mem_pow]; exact ⟨(· ()), fun h _ => h⟩

theorem exists_map_copy (c : T.Countable) (o : On Tᶜ A) {P : Ω.Sub κ} (p : On Tᶜ P) (b : On Tᶜ B) (f : Ω.Map ι κ) :
    ∃ g, perm g A = A ∧ perm g P = P ∧ perm g B = B ∧ On Tᶜ (perm g f.graph) := by
  obtain ⟨U, l, cU, u⟩ := On.exists_countable o
  obtain ⟨U', l', cU', u'⟩ := On.exists_countable p
  obtain ⟨U'', l'', cU'', u''⟩ := On.exists_countable b
  obtain ⟨g, W, e, -, -, d, w⟩ := exists_perm_fresh ((cU.union cU').union cU'') c f.graph
  exact ⟨g, On.fixed (by sites) e, On.fixed (by sites) e, On.fixed (by sites) e, by sites⟩

variable [Complete Ω]

theorem exists_map_off (h : k.Rich) {P : Ω.Sub κ} (a : k A) (p : k P) (l : rk A ≤ rk P) (c : T.Countable) (o : On Tᶜ A) (o' : On Tᶜ P) :
    ∃ f : Ω.Map ι κ, k.HasMap f ∧ On Tᶜ f.graph ∧ f.range ≤ P ∧ A ⊓ f.ker = ⊥ := by
  obtain ⟨f, m, r, e⟩ := h.exists_general_map (Y := fun _ : Unit => A) (fun _ => le_baseConstantPart a) p
  have z : A ⊓ f.ker = ⊥ := rk_eq_zero.1 (by linarith [f.rk_exact A, e (), min_eq_left l])
  obtain ⟨g, ga, gp, -, w⟩ := exists_map_copy c o o' (B := ⊤) (by simp) f
  refine ⟨(perm g).onMap f, by rw [Class.HasMap, graph_perm]; exact k.perm_mem g m, by simpa using w, ?_, ?_⟩
  · simpa [gp] using (perm g).mono r
  · simpa [ga] using congr(perm g $z)

theorem exists_const_off (h : k.Rich) (p : 0 ≤ q) (c : S.Countable) : ∃ (n : ℕ) (Q : Ω.Sub (Fin n)), k Q ∧ On Sᶜ Q ∧ rk Q = q := by
  obtain ⟨Q, m, -, -, e⟩ := h.exists_between (ι := Fin ⌈q⌉₊) k.bot k.top bot_le (t := q) (by simpa) (by simpa using Nat.le_ceil q)
  obtain ⟨g, o⟩ := exists_on_compl c Q
  exact ⟨_, perm g Q, by simpa, o, by simpa⟩

omit [Complete Ω] in
def Pulled (k : SubField Ω) (B : Ω.Sub Unit) (q ε : ℝ) (A : Ω.Sub ι) : Prop := ∃ (κ : Type) (_ : Finite κ) (f : Ω.Map ι κ) (Q : Ω.Sub κ),
  k.HasMap f ∧ k Q ∧ Indep Q B ∧ f.range ≤ Q ∧ rk Q ≤ q ∧ dist A (f.preimage (B.pow κ)) ≤ ε

namespace Pulled

theorem nonneg : Pulled k B q ε A → 0 ≤ q := fun ⟨_, _, _, _, _, _, _, _, l, _⟩ => (rk_nonneg _).trans l

theorem mono (h : Pulled k B q ε A) (l : q ≤ q') (l' : ε ≤ δ) : Pulled k B q' δ A :=
  have ⟨κ, _, f, Q, a, b, c, d, e, n⟩ := h; ⟨κ, ‹_›, f, Q, a, b, c, d, e.trans l, n.trans l'⟩

theorem near (h : Pulled k B q ε A) (l : dist A' A ≤ δ) : Pulled k B q (δ + ε) A' :=
  have ⟨κ, _, f, Q, a, b, c, d, e, n⟩ := h; ⟨κ, ‹_›, f, Q, a, b, c, d, e, (dist_triangle ..).trans (add_le_add l n)⟩

theorem of_dist (l : dist C B ≤ ε) : Pulled k B 1 ε C :=
  ⟨Unit, inferInstance, 1, ⊤, by simp, k.top, .top_left, le_top, by simp, by simpa⟩

theorem copy (h : Pulled k B q ε A) (g) : Pulled k (perm g B) q ε (perm g A) := by
  obtain ⟨κ, _, f, Q, a, b, c, d, e, n⟩ := h
  exact ⟨κ, ‹_›, (perm g).onMap f, perm g Q, by rw [Class.HasMap, graph_perm]; exact k.perm_mem g a, by simpa, c.perm g, by simpa using (perm g).mono d, by simpa,
    by rw [← (perm g).dist_eq] at n; simpa [-Emb.dist_eq] using n⟩

theorem inf (h : Pulled k B q ε A) (h' : Pulled k B q' δ A') : Pulled k B (q + q') (ε + δ) (A ⊓ A') := by
  obtain ⟨κ, _, f, Q, a, b, c, d, e, n⟩ := h
  obtain ⟨κ', _, f', Q', a', b', c', d', e', n'⟩ := h'
  refine ⟨κ ⊕ κ', inferInstance, f.pair f', Q.prod Q', a.pair a', k.prod b b', by sites, Lin.Map.image_le_iff.2 fun x t => ?_, by simp; linarith, ?_⟩
  · simpa using And.intro (Lin.Map.image_le_iff.1 d t) (Lin.Map.image_le_iff.1 d' t)
  · convert (dist_inf_inf ..).trans (add_le_add n n'); ext; simp

theorem exists_near (h : Pulled k B q ε A) {F : SubField Ω} (l : k ≤ F) (b : F B) : ∃ Z, F Z ∧ dist A Z ≤ ε :=
  have ⟨_, _, _, _, a, _, _, _, _, n⟩ := h; ⟨_, F.relPreimage (l a) (F.pow b), n⟩

variable (rich : k.Rich)
include rich

theorem into (h : Pulled k B q ε A) {P : Ω.Sub μ} (p : k P) (i : Indep P B) (l : q ≤ rk P) (c : T.Countable) (oA : On Tᶜ A) (oP : On Tᶜ P)
    (oB : On Tᶜ B) : ∃ f : Ω.Map ι μ, k.HasMap f ∧ On Tᶜ f.graph ∧ f.range ≤ P ∧ dist A (f.preimage (B.pow μ)) ≤ ε := by
  obtain ⟨κ, _, f, Q, a, b, j, d, e, n⟩ := h
  obtain ⟨U, S, -, cS, ds, u, s⟩ := i.exists_countable
  obtain ⟨U', S', -, -, ds', u', s'⟩ := j.exists_countable
  obtain ⟨θ, m, o, r, z⟩ := exists_map_off rich b p (e.trans l) (cS.mono (Set.inter_subset_left (t := S'))) (by sites) (by sites)
  have r' : (θ.comp f).range ≤ P := le_trans (by rw [Lin.Map.range, Lin.Map.image_comp]; exact θ.image_mono le_top) r
  have n' : dist A ((θ.comp f).preimage (B.pow μ)) ≤ ε := by
    rwa [Lin.Map.preimage_comp, ← preimage_inf_range d, inf_preimage_pow (by sites) j z, preimage_inf_range d]
  have m' := m.comp a
  generalize θ.comp f = F at r' n' m'
  obtain ⟨g, ga, gp, gb, w⟩ := exists_map_copy c oA oP oB F
  exact ⟨(perm g).onMap F, by rw [Class.HasMap, graph_perm]; exact k.perm_mem g m', by simpa using w, by simpa [gp] using (perm g).mono r',
    by rw [← (perm g).dist_eq] at n'; simpa [-Emb.dist_eq, ga, gb] using n'⟩

theorem into' (h : Pulled k B q ε A) {P : Ω.Sub μ} (p : k P) (i : Indep P B) (l : q ≤ rk P) :
    ∃ f : Ω.Map ι μ, k.HasMap f ∧ f.range ≤ P ∧ dist A (f.preimage (B.pow μ)) ≤ ε := by
  simpa using h.into rich p i l Set.countable_empty

theorem trans (h : Pulled k B q ε A) (h' : Pulled k R q' δ B) : Pulled k R (q * q') (ε + q * δ) A := by
  obtain ⟨κ, _, g, Q, a, b, c, d, e, n⟩ := h'
  obtain ⟨S, cS, oB, oR, oQ, og⟩ := Site.exists_large ((eventually_on B).and ((eventually_on R).and ((eventually_on Q).and (eventually_on g.graph))))
  obtain ⟨m, P, p, oP, rfl⟩ := exists_const_off rich h.nonneg cS
  obtain ⟨f, a', d', n'⟩ := h.into' rich p (by sites) le_rfl
  let F : Ω.Map (Fin m) (Fin m × κ) := (g.right _).comp (.ofMat (.pull Prod.fst))
  have mF (C : Class Ω) (h : C.HasMap g) : C.HasMap F := h.right.comp (by simp)
  have rF : F.image P ≤ P.tens Q := by
    refine Lin.Map.image_le_iff.2 fun x hx => Lin.Map.mem_preimage.2 (mem_tens.2 ⟨fun c => ?_, fun i => ?_⟩)
    · have : (fun p : Fin m × Unit => x p.1) ∈ (P.tens g.graph).map (Mat.fst.right _) := by
        rw [← tens_map (by sites)]; simpa using hx
      obtain ⟨y, hy, e⟩ := mem_map.1 this
      convert (mem_tens.1 hy).1 (.inr c) using 2 with i
      have := congr($(Lin.Map.mem_graph.1 ((mem_tens.1 hy).2 i)) c)
      have e (u) : y (i, .inl u) = x i := by simpa using congr($e (i, u))
      simpa [F, e] using this
    · simpa [F] using Lin.Map.image_le_iff.1 d (mem_top (x := fun _ => x i))
  have pF : F.preimage (R.pow _) = (g.preimage (R.pow κ)).pow _ := by ext; simp [F]
  refine ⟨_, inferInstance, F.comp f, P.tens Q, (mF _ a).comp a', k.tens p b, by sites, ?_, by rw [rk_tens (by sites)]; gcongr; simp, ?_⟩
  · rw [Lin.Map.range, Lin.Map.image_comp]; exact (F.image_mono d').trans rF
  rw [Lin.Map.preimage_comp, pF]
  refine (dist_triangle ..).trans (add_le_add n' ?_)
  rw [← preimage_inf_range d', ← preimage_inf_range d' ((g.preimage _).pow _)]
  refine (f.dist_preimage_le ..).trans ?_
  rw [dist_inf_pow_right (by sites) (by sites)]; gcongr; simp

theorem sup (h : Pulled k B q ε A) (i : Indep B Z) (j : Indep A Z) : Pulled k (B ⊔ Z) q (ε * (1 - rk Z)) (A ⊔ Z.pow ι) := by
  obtain ⟨U, S, cU, cS, ds, u, s⟩ := i.exists_countable
  obtain ⟨U', S', -, -, ds', u', s'⟩ := j.exists_countable
  obtain ⟨m, P, p, oP, rfl⟩ := exists_const_off rich h.nonneg (cU.union cS)
  obtain ⟨f, a, o, d, n⟩ := h.into rich p (by sites) le_rfl (cS.mono (Set.inter_subset_left (t := S'))) (by sites) (by sites) (by sites)
  refine ⟨_, inferInstance, f, P, a, p, by sites, d, le_rfl, ?_⟩
  rw [show (B ⊔ Z).pow (Fin m) = B.pow _ ⊔ Z.pow _ by simpa using inf_pow_sup (X := (⊤ : Ω.Sub (Fin m))) (Q := B) (Q' := Z) .top_left .top_left,
    preimage_sup_pow (by sites) (by sites), dist_sup_pow j (by sites)]
  gcongr; exact sub_nonneg.2 (rk_le_one _)

theorem sup_const (c : k C) (i : Indep C B) : Pulled k B (1 - rk C) 0 (C ⊔ B) := by
  obtain ⟨U, S, -, cS, ds, u, s⟩ := i.exists_countable
  obtain ⟨Q, m, o, e⟩ := rich.exists_isCompl_off (le_baseConstantPart c) cS (by sites)
  have : On Sᶜ (projAlong e.symm).graph := hasMap_projAlong e.symm o (by sites)
  refine ⟨Unit, inferInstance, projAlong e.symm, Q, hasMap_projAlong _ m c, m, by sites, (image_projAlong ..).trans_le inf_le_right, ?_, ?_⟩
  · have := rk_add_of_isCompl e; simp at this; linarith
  · rw [preimage_pow (by sites)]; simp

theorem swap (b : old k B) (g) (e : 0 < ε) : Pulled k B 1 ε (perm g B) := by
  obtain ⟨Θ, m, p, d⟩ := rich.constantElement_iff_exists_packing.1 b g ε e
  let f := Lin.Map.ofGraph Θ.relSymm (by rw [← p.target]; ext; simp only [mem_map_fst, mem_map_snd, rel_relSymm]) <| le_bot_iff.1 fun x h => by
    have : Sum.elim x 0 ∈ (⊥ : Ω.Sub (Unit ⊕ Unit)) := p.injective ▸ ⟨rel_relSymm.1 (mem_comap_inr.1 h), by simp [Pi.zero_def]⟩
    exact mem_bot.2 (funext fun i => congr($(mem_bot.1 this) (.inl i)))
  refine ⟨Unit, inferInstance, f, ⊤, by simpa [f, Class.HasMap] using k.relSymm m, k.top, .top_left, le_top, by simp, ?_⟩
  rw [dist_comm]; convert d.le
  ext y; rw [mem_turn, Lin.Map.preimage, Lin.Map.graph_ofGraph, relPreimage_relSymm, pow_one_copy, mem_relImage]
  exact exists_congr fun x => and_congr_right' ⟨fun h _ => h, (· ())⟩

theorem exists_relation {A' : Ω.Sub κ} (h : Pulled k B q ε A) (h' : Pulled k B q ε A') :
    ∃ Γ : Ω.Sub (ι ⊕ κ), Pulled k B q 0 Γ ∧ dist A (Γ.comap .inl) ≤ ε ∧ dist A' (Γ.comap .inr) ≤ ε := by
  obtain ⟨S, cS, o⟩ := exists_on B
  obtain ⟨m, P, p, oP, rfl⟩ := exists_const_off rich h.nonneg cS
  obtain ⟨f, a, d, n⟩ := h.into' rich p (by sites) le_rfl
  obtain ⟨f', a', d', n'⟩ := h'.into' rich p (by sites) le_rfl
  refine ⟨_, ⟨_, inferInstance, f.copair f', P, a.copair a', p, by sites, Lin.Map.image_le_iff.2 fun x _ => ?_, le_rfl, (dist_self _).le⟩, ?_, ?_⟩
  · rw [Lin.Map.mem_preimage, Lin.Map.copair_apply]; exact add_mem (d (by simp)) (d' (by simp))
  · convert n; ext; simp
  · convert n'; ext; simp

end Pulled

namespace IsPower
variable {j : ℕ} {A : Ω.Sub Unit}

theorem mem (h : IsPower B j A) {F : SubField Ω} (b : F B) : F A := by
  induction h with
  | zero => exact F.top
  | succ g _ _ a => exact F.inf a (F.perm_mem g b)

theorem rk_eq (h : IsPower B j A) : rk A = rk B ^ j := by
  induction h with
  | zero => simp
  | succ g _ i a => simp [i.rk_inf, a, pow_succ]

theorem «exists» (B : Ω.Sub Unit) : ∀ j, ∃ A, IsPower B j A
  | 0 => ⟨_, .zero⟩
  | j + 1 => have ⟨A, h⟩ := «exists» B j; have ⟨g, i⟩ := exists_indep A B; ⟨_, h.succ g i⟩

theorem pulled (h : IsPower B j A) (rich : k.Rich) (b : old k B) (l : rk B < 1) (e : 0 < ε) : Pulled k B ((1 - rk A) / (1 - rk B)) ε A := by
  induction h generalizing ε with
  | zero => exact ⟨Unit, inferInstance, 0, ⊥, by simp, k.bot, .bot_left, by simp, by simp, by
      rw [show (0 : Ω.Map Unit Unit).preimage _ = ⊤ by ext; simp]; simpa using e.le⟩
  | @succ j A g h i ih =>
    obtain ⟨U, S, -, cS, ds, u, s⟩ := i.exists_countable
    obtain ⟨C, m, o, c⟩ := rich.exists_isCompl_off (h.mem b) cS (by sites)
    have r := rk_add_of_isCompl c
    have iC : Indep C (perm g B) := by sites
    convert (ih (half_pos e)).inf ((Pulled.sup_const rich m iC).trans rich (.swap rich b g (half_pos e)) |>.mono le_rfl (δ := ε / 2) ?_) using 1
    · simp at r; rw [i.rk_inf, Emb.rk_eq, ← r]; field_simp [show rk A + rk C - rk B ≠ 0 by linarith]; grind
    · ring
    · have := inf_sup_pow i iC
      simp only [c.inf_eq_bot, pow_one_copy, bot_sup_eq] at this
      conv_lhs => rw [this, ← inf_assoc, inf_sup_self]
    · nlinarith [rk_nonneg C]

end IsPower
end Maass.Anchored

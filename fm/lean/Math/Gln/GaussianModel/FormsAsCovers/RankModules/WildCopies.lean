import Gln.GaussianModel.FormsAsCovers.RankModules.WildModules.Defs
import Gln.GaussianModel.Foundations.Laurent.OperatorCorrespondence.Matrix

noncomputable section
namespace FormsAsCovers.Labels
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples Lin.Sub Filter
open GaussianFoundations.Galois (SitedFieldEmbedding turn)

variable {k V : Lin} [Tensor k] [Complete k] [Products k] [Ranked V] (j : Emb k V) {ι κ : Type} [Finite ι] [Finite κ]

structure Copies (S : Set Site) (P : Laurent.Sym → V.Sub Unit) : Prop where
  countable : S.Countable
  congr {g h : Laurent.Sym} : (∀ s ∈ S, g s = h s) → P g = P h
  keeps (g : Laurent.Sym) {a : Op k} : Lies Sᶜ a → Keeps ((g • a).map j.toHom) (P g)
  swaps {g : Laurent.Sym} {R : Set Site} (t : Finset (Op k × Laurent.Sym)) : R.Countable → (∀ s ∈ R, g s = s) →
    ∃ θ : (Op k)ˣ, Lies Rᶜ θ.1 ∧ ∀ p ∈ t, θ * p.1 = g • p.1 * θ ∧ img (θ.1.map j.toHom) (P p.2) = P (g * p.2)

namespace Copies
set_option linter.unusedSectionVars false

def late (P : Laurent.Sym → V.Sub Unit) (g : Laurent.Sym) : Filter (Op k)ˣ :=
  ⨅ p : Op k × Laurent.Sym, 𝓟 {θ | θ * p.1 = g • p.1 * θ ∧ img (θ.1.map j.toHom) (P p.2) = P (g * p.2)}

theorem isUnit (θ : (Op k)ˣ) : IsUnit (θ.1.map j.toHom) := θ.isUnit.map (Op.mapHom j.toHom)

theorem app_op (f : Mat ι κ) (a : Op V) (v) : f.app (fun i => a (v i)) = fun i => a (f.app v i) :=
  funext (f.app_natural (.mk' a (map_add a)) v)

def turnEmb {θ : Op V} (u : IsUnit θ) : Emb V V :=
  ⟨.mk' (turn θ.graph) (by simp [Op.turn_eq_iff u, Op.apply_mem_turn u]) (fun f X => by ext; simp [Op.mem_turn_graph, app_op])
    (by simp [Op.turn_eq_iff u, Op.apply_mem_turn u, app_op]), fun {ι} _ X => by
      classical
      have := Fintype.ofFinite ι
      let f := Stable.matMap fun a b : ι => if a = b then θ else 0
      have e v : f v = fun i => θ (v i) := by ext; simp [f, DFunLike.ite_apply]
      rw [← f.rk_image_eq (X := X) (funext e ▸ (Op.isUnit_iff_bijective.1 u).1.comp_left)]
      exact congrArg rk (show turn θ.graph X = _ by ext; simp [Op.mem_turn_graph, e])⟩

structure FormulaCopies (P : Laurent.Sym → V.Sub Unit) (x : Laurent.Sym → V.Sub ι) : Prop where
  sites : ∃ S : Set Site, S.Countable ∧ (∀ g h : Laurent.Sym, (∀ s ∈ S, g s = h s) → x g = x h) ∧
    ∀ (g : Laurent.Sym) (a : Op k), Lies Sᶜ a → ∀ v ∈ x g, (fun i => (g • a).map j.toHom (v i)) ∈ x g
  turns (g h) : ∀ᶠ θ in late j P g, turnEmb (isUnit j θ) (x h) = x (g * h)

variable {j} {P : Laurent.Sym → V.Sub Unit} {x y : Laurent.Sym → V.Sub ι} {S R : Set Site}

namespace FormulaCopies

theorem top : FormulaCopies j P fun _ => (⊤ : V.Sub ι) := ⟨⟨∅, by simp⟩, by simp⟩

theorem inf : FormulaCopies j P x → FormulaCopies j P y → FormulaCopies j P fun g => x g ⊓ y g := fun ⟨⟨_, c, e, k⟩, t⟩ ⟨⟨_, c', e', k'⟩, t'⟩ =>
  ⟨⟨_, c.union c', fun g h q => congrArg₂ _ (e g h (by grind)) (e' g h (by grind)), fun g a l v m =>
    ⟨k g a (l.mono (by grind)) v m.1, k' g a (l.mono (by grind)) v m.2⟩⟩,
    fun g h => ((t g h).and (t' g h)).mono fun _ q => by rw [Hom.map_inf, q.1, q.2]⟩

theorem map (f : Mat ι κ) : FormulaCopies j P x → FormulaCopies j P fun g => (x g).map f := fun ⟨⟨_, c, e, k⟩, t⟩ =>
  ⟨⟨_, c, fun g h q => congrArg _ (e g h q), fun g a l _ ⟨v, m, q⟩ => ⟨_, k g a l v m, q ▸ app_op ..⟩⟩,
    fun g h => (t g h).mono fun _ q => by rw [Hom.map_map, q]⟩

theorem comap (f : Mat κ ι) : FormulaCopies j P x → FormulaCopies j P fun g => (x g).comap f := fun ⟨⟨_, c, e, k⟩, t⟩ =>
  ⟨⟨_, c, fun g h q => congrArg _ (e g h q), fun g a l _ m => by rw [Lin.Sub.mem_comap, app_op]; exact k g a l _ m⟩,
    fun g h => (t g h).mono fun _ q => by rw [Hom.map_comap, q]⟩

theorem copy (b : Laurent.Sym) : FormulaCopies j P x → FormulaCopies j P fun g => x (g * b) := fun ⟨⟨S, c, e, k⟩, t⟩ =>
  ⟨⟨_, c.image b, fun g h q => e _ _ fun s m => q _ ⟨s, m, rfl⟩, fun g a l => by
    simpa only [mul_smul, smul_inv_smul] using k (g * b) _ ((l.image b⁻¹).mono (by rintro _ ⟨s, n, rfl⟩ m; exact n ⟨_, m, by simp⟩))⟩,
    fun g h => t g (h * b)⟩

end FormulaCopies

theorem named_perm_subspace (X : k.Sub ι) : FormulaCopies j P fun g => j (perm g X) := by
  have := Fintype.ofFinite ι
  refine Laurent.mem_of_graphs (P := ⟨fun X => FormulaCopies j P fun g => j (perm g X), by simpa using .top, fun a b => by simpa using a.inf b,
    fun a => by simpa using a.map _, fun a => by simpa using a.comap _⟩) (fun a => ?_) X
  have e g : j (perm g a.graph) = ((g • a).map j.toHom).graph := by simp
  have mul {a b c d : Op k} (h : a * b = c * d) v : a.map j.toHom (b.map j.toHom v) = c.map j.toHom (d.map j.toHom v) := by
    have := congrArg (Op.mapHom j.toHom) h
    rw [map_mul, map_mul] at this; exact congr($this v)
  obtain ⟨S, c, l⟩ := exists_lies a
  simp only [e]
  refine ⟨⟨S, c, fun g h q => by rw [l.congr q], fun g b o v m => ?_⟩, fun g h => mem_iInf_of_mem (h • a, h) fun θ q => ?_⟩
  · rw [mem_graph] at m ⊢
    rw [← m]; exact mul (by rw [← smul_mul', ← smul_mul', (Apart.commute ⟨S, l, o⟩).eq]) _
  · refine (Op.turn_eq_iff (isUnit j θ)).2 fun v => ?_
    simp only [mem_graph, mul_smul, ← mul q.1, (Op.isUnit_iff_bijective.1 (isUnit j θ)).1.eq_iff]

variable (h : Copies j S P)
include h

theorem named : FormulaCopies j P P := by
  refine ⟨⟨S, h.countable, fun _ _ => h.congr, fun g a l v m => keeps_iff.1 (h.keeps g l) (v ()) m⟩, fun g b => mem_iInf_of_mem (0, b) fun θ q => ?_⟩
  refine (Op.turn_eq_iff (isUnit j θ)).2 fun v => ?_
  simp [← q.2, (Op.isUnit_iff_bijective.1 (isUnit j θ)).1.eq_iff]

theorem frequently {g : Laurent.Sym} (c : R.Countable) (f : ∀ s ∈ R, g s = s) : ∃ᶠ θ in late j P g, Lies Rᶜ θ.1 :=
  (hasBasis_iInf_principal_finite _).frequently_iff.2 fun _ t => (h.swaps t.toFinset c f).imp fun _ q =>
    ⟨Set.mem_iInter₂.2 fun p m => q.2 p (t.mem_toFinset.2 m), q.1⟩

theorem exists_sited : ∃ (N : Lin) (_ : Sited N) (i : SitedFieldEmbedding k N) (e : Emb N V) (Q : N.Sub Unit),
    (∀ {ι : Type} [Finite ι] (X : k.Sub ι), e (i X) = j X) ∧ On S Q ∧ (∀ g, e (perm g Q) = P g) ∧ i.range.Swaps ⊤ ∧
    ∀ {ι : Type} [Finite ι] {X : N.Sub ι} {T} {a : Op k}, On T X → Lies Tᶜ a → ∀ v ∈ X, (fun n => a.map i.toHom (v n)) ∈ X := by
  let C : Class V := ⟨fun X => ∃ x, FormulaCopies j P x ∧ x 1 = X, ⟨_, .top, rfl⟩, fun ⟨_, a, p⟩ ⟨_, b, q⟩ => ⟨_, a.inf b, congrArg₂ _ p q⟩,
    fun ⟨_, a, p⟩ => ⟨_, a.map _, congrArg _ p⟩, fun ⟨_, a, p⟩ => ⟨_, a.comap _, congrArg _ p⟩⟩
  have key {ι : Type} [Finite ι] g (X : C.lin.Sub ι) : ∃ Y : C.lin.Sub ι, ∀ {x}, FormulaCopies j P x → x 1 = C.incl X → C.incl Y = x g := by
    obtain ⟨x, n, e⟩ := C.incl_mem X
    refine ⟨C.toLin (x g) ⟨_, n.copy g, rfl⟩, fun m q => ?_⟩
    obtain ⟨θ, -, a, b⟩ := ((h.frequently Set.countable_empty (by simp)).and_eventually ((n.turns g 1).and (m.turns g 1))).exists
    rw [q, ← e, a] at b; exact b
  choose p eq using @key
  have name {ι : Type} [Finite ι] (X : C.lin.Sub ι) : FormulaCopies j P (fun g => C.incl (p g X)) ∧ C.incl (p 1 X) = C.incl X := by
    obtain ⟨x, n, e⟩ := C.incl_mem X
    simp only [eq _ X n e]; exact ⟨n, e⟩
  have swap {ι : Type} [Finite ι] (X : C.lin.Sub ι) {g : Laurent.Sym} {R : Set Site} (c : R.Countable) (f : ∀ s ∈ R, g s = s) :
      ∃ θ : (Op k)ˣ, Lies Rᶜ θ.1 ∧ turnEmb (isUnit j θ) (C.incl X) = C.incl (p g X) := by
    simpa only [(name X).2, mul_one] using ((h.frequently c f).and_eventually ((name X).1.turns g 1)).exists
  let s : Sited C.lin := {
    perm g := ⟨.mk' (p g) (fun X Y => C.incl_eq_iff.1 (eq g _ ((name X).1.inf (name Y).1) (congrArg₂ _ (name X).2 (name Y).2)))
      (fun f X => C.incl_eq_iff.1 (eq g _ ((name X).1.map f) (congrArg _ (name X).2)))
      fun f X => C.incl_eq_iff.1 (eq g _ ((name X).1.comap f) (congrArg _ (name X).2)), fun X => by
        obtain ⟨θ, -, e⟩ := swap X (g := g) Set.countable_empty (by simp)
        exact (C.rk_incl (p g X)).symm.trans (by rw [← e, Emb.rk_eq, C.rk_incl])⟩
    perm_one X := C.incl_eq_iff.1 (name X).2
    perm_mul g b X := C.incl_eq_iff.1 (eq g (p b X) ((name X).1.copy b) rfl).symm
    exists_fixed X := (name X).1.sites.imp fun _ q => ⟨q.1, fun g f => C.incl_eq_iff.1 ((q.2.1 g 1 f).trans (name X).2)⟩ }
  have one {ι : Type} [Finite ι] (X : k.Sub ι) : j (perm 1 X) = j X := by simp
  let i : SitedFieldEmbedding k C.lin := ⟨⟨.mk' (fun X => C.toLin (j X) ⟨_, named_perm_subspace X, one X⟩) (fun X Y => C.incl_eq_iff.1 (j.map_inf X Y))
    (fun f X => C.incl_eq_iff.1 (j.map_map f X)) fun f X => C.incl_eq_iff.1 (j.map_comap f X), fun X => (C.rk_incl _).symm.trans (j.rk_eq X)⟩,
    fun g X => C.incl_eq_iff.1 (eq g (C.toLin (j X) ⟨_, named_perm_subspace X, one X⟩) (named_perm_subspace X) (one X)).symm⟩
  have same (a : Op k) (v : C.lin.M) : a.map i.toHom v = a.map j.toHom v :=
    (mem_graph (x := Sum.elim (fun _ => v) fun _ => a.map j.toHom v)).1 <| by
      rw [Op.graph_map]; show _ ∈ j a.graph; rw [← Op.graph_map]; exact (mem_graph (L := V)).2 rfl
  let Q := C.toLin _ ⟨_, h.named, rfl⟩
  refine ⟨_, s, i, C.emb, Q, fun _ => rfl, ⟨S, le_rfl, h.countable, fun g f => C.incl_eq_iff.1 ((eq g Q h.named rfl).trans (h.congr (h := 1) f))⟩,
    fun g => eq g Q h.named rfl, fun g R c f ι _ X _ ε pos => ?_, ?_⟩
  · obtain ⟨θ, l, e⟩ := swap X c f
    refine ⟨(θ.1.map i.toHom).graph, by simp, by simpa using Op.lies_iff.1 l, Op.isPacking_graph.2 (isUnit i.toEmb θ), (dist_le_zero.2 ?_).trans_lt pos⟩
    replace e := (Op.turn_eq_iff (isUnit j θ)).1 e
    simp only [Op.turn_eq_iff (isUnit i.toEmb θ), same]; exact e
  · rintro ι _ X T a ⟨U, sub, cU, fix⟩ l
    obtain ⟨W, cW, -, keeps⟩ := (name X).1.sites
    obtain ⟨A, out, cA, l⟩ := l.exists_countable
    obtain ⟨b, d⟩ := Site.exists_disjoint cA (cU.union cW)
    obtain ⟨g, u, v⟩ := Site.exists_glue₂ cU cA 1 b (by grind) (by simpa using d.mono_left Set.subset_union_left)
    have := keeps g⁻¹ _ ((l.image g).mono (by rw [Set.image_congr v]; grind))
    rw [inv_smul_smul, show p g⁻¹ X = X from fix _ fun s m => Equiv.Perm.inv_eq_iff_eq.2 (u s m).symm] at this
    simp only [same]; exact this

end Copies
end FormsAsCovers.Labels

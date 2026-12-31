import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.PullbackGeneration

noncomputable section

namespace SteinbergForms.Cover.Lengths
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Maass RankTwoForms Filter Topology Filling Lin.Sub
open Filling.Divisor (poles deg)
open Maass.Reduction.ValuationRanks.Valuations (diag)
open Frac (of S)

variable {K : Lin} [Tensor K] {ι κ : Type} [Finite ι] [Finite κ] {U : Set Site} {g : Laurent.Sym}

theorem smul_graph_ext {f f' : K.Map ι κ} (h : f.graph = f'.graph) : f = f' := Lin.Map.graph_injective h

local instance instMulActionSymMap : MulAction Laurent.Sym (K.Map ι κ) where
  smul g := (perm g).onMap
  one_smul f := smul_graph_ext ((Hom.map_graph _).symm.trans (by simp [-Hom.map_graph]))
  mul_smul g h f := smul_graph_ext (show ((perm _).onMap f).graph = ((perm g).onMap ((perm h).onMap f)).graph by simp [← Hom.map_graph, Sited.perm_mul])

theorem graph_smul (g : Laurent.Sym) (f : K.Map ι κ) : (g • f).graph = perm g f.graph := (Hom.map_graph _).symm

theorem image_smul (g : Laurent.Sym) (f : K.Map ι κ) : (g • f).range = perm g f.range ∧ (g • f).ker = perm g f.ker := by simp; exact ⟨rfl, rfl⟩

section
variable {a b : ℕ → Type} [∀ i, Finite (a i)] [∀ i, Finite (b i)] {f : ∀ i, K.Map (a i) (b i)}

local instance instNominalForallMap : Nominal (∀ i, K.Map (a i) (b i)) := ⟨fun f => have ⟨S, c, o⟩ := exists_on_family fun i => (f i).graph
  ⟨S, by simp, c, fun g h => funext fun i => smul_graph_ext ((graph_smul ..).trans (On.fixed (o i) h))⟩⟩

theorem on_of_apart {z : Laurent.Frame} (h : f ⫫ z) (i) : On (Set.range z)ᶜ (f i).graph :=
  have ⟨S, l, c, k⟩ := Laurent.Frame.apart_iff.1 h.symm
  ⟨S, l, c, fun g h => (graph_smul ..).symm.trans (congrArg _ (congrFun (k g h) i))⟩

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] [ValuedField K] {Y : Fibre n K} {D : Filling.Divisor n} {𝒰 : Ultrafilter ℕ} {Γ P : Type} [Group Γ] {G : DimGroup}
  [MulAction G P] {V : Variety K G P} {T : Y.Toric Γ} (v : V.Var) (𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m) (M : SteinbergForms.Frame K G P) (α : ℕ → Cell G)
  (L : 𝒜.Line) {k : ℕ → ℕ} (e : ∀ i, K.Map (Fin (k i)) Unit) (c : ∀ i, K.Map Unit (Fin (k i)))
set_option linter.unusedSectionVars false

structure IsJet (α : Cell G) (e : K.Map ι Unit) : Prop where
  field : v.field e.graph
  ker : M.space.pow ι ⊓ e.ker = (M.K v.pt α).pow ι

def IsSection : Prop := ∀ i, v.const (c i).graph ∧ (c i).range ≤ M.space.pow _

variable (𝒰) in
theorem exists_op : ∃ x : Op (FieldUltrapower 𝒰 K), x.graph = ulim 𝒰 fun i => ((e i).comp (c i)).graph := Op.exists_graph.2 (by rw [← ultralimit_map₂, ← ultralimit_comap]; simp)

variable (𝒰) in
def section' : Op (FieldUltrapower 𝒰 K) := (exists_op 𝒰 e c).choose

theorem graph_section : (section' 𝒰 e c).graph = ulim 𝒰 fun i => ((e i).comp (c i)).graph := (exists_op 𝒰 e c).choose_spec

theorem smul_section : g • section' 𝒰 e c = section' 𝒰 (g • e) (g • c) := Op.graph_inj.1 (by
  rw [Op.graph_smul, graph_section, graph_section, ← ultralimit_perm]; simp only [Lin.Map.graph_comp, Hom.map_relComp, Pi.smul_apply, graph_smul])

structure IsChart : Prop where
  line : 𝒜.IsLine L
  width : 𝒜.width L = (M.width ·.2)
  jet (i) : IsJet v M (α i) (e i)
  mem {s} : IsSection v M s → section' 𝒰 e s ∈ 𝒜.Hom 1 L
  spans {Λ f} : 𝒜.IsLine Λ → (∀ s, 𝒜.width Λ s < 0) → f ∈ 𝒜.Hom Λ L →
    ∃ (r : ℕ) (c : Fin r → _), (∀ j, IsSection v M (c j)) ∧ Rows.Spans 𝒜.toLines 1 (section' 𝒰 e <| c ·) Λ f

variable {v 𝒜 M α L e c}

theorem IsSection.smul (h : IsSection v M c) (fix : ∀ s ∈ M.sites, g s = s) : IsSection v M (g • c) := fun i =>
  ⟨graph_smul g (c i) ▸ v.const.perm_mem g (h i).1, (image_smul ..).1.trans_le (((perm g).mono (h i).2).trans_eq (On.fixed (Class.pow _ M.on_space) fix))⟩

theorem IsChart.smul (h : IsChart v 𝒜 M α L e) (fix : ∀ s ∈ M.sites, g s = s) : IsChart v 𝒜 M α (g • L) (g • e) where
  line := 𝒜.isLine_smul g h.line
  width := (𝒜.width_smul ..).trans h.width
  jet i := ⟨graph_smul g (e i) ▸ v.field.perm_mem g (h.jet i).field, by
    rw [Pi.smul_apply, (image_smul ..).2, ← On.fixed (Class.pow _ M.on_space) fix, ← Hom.map_inf, (h.jet i).ker, On.fixed (Class.pow _ (M.on_K ..)) fix]⟩
  mem s := by simpa [smul_section] using 𝒜.smul_mem g (h.mem (s.smul (g := g⁻¹) fun s m => Equiv.Perm.inv_eq_iff_eq.2 (fix s m).symm))
  spans l w m := by
    obtain ⟨r, c, s, b, m, q⟩ := h.spans (𝒜.isLine_smul g⁻¹ l) (by rwa [𝒜.width_smul]) (inv_smul_smul g L ▸ 𝒜.smul_mem g⁻¹ m)
    exact ⟨r, g • c, fun j => (s j).smul fix, g • b, fun j => by simpa using 𝒜.smul_mem g (m j), by simpa [Finset.smul_sum, smul_section] using congr(g • $q)⟩

theorem IsChart.exists_apart [Unbounded (𝒰 : Filter ℕ)] (h : IsChart v 𝒜 M α L e) {z : Laurent.Frame} (d : Disjoint M.sites (.range z)) :
    ∃ (L : _) (e : ∀ i, K.Map (Fin (k i)) Unit), IsChart v 𝒜 M α L e ∧ L ⫫ z ∧ e ⫫ z :=
  have sites : (Subtype.val : M.sites → Site) ⫫ z := Lies.apart ⟨_, le_rfl, M.countable, fun _ h => funext fun s => h s s.2⟩ z.lies d
  have ⟨_, fix, a⟩ := sites.exists_copy (L, e)
  ⟨_, _, h.smul fun s m => congrFun fix ⟨s, m⟩, prod_apart.1 a⟩

variable [Unbounded (𝒰 : Filter ℕ)] (h : v.IsForms 𝒰 𝒜)

include h in
theorem exists_isChart (m : M ∈ v.frames) : ∃ t : ℕ → Set (Cell G), (∀ i, t i ∈ G.thin) ∧ ∀ α : ℕ → Cell G, (∀ i, α i ∈ t i) →
    ∃ (L : _) (k : ℕ → ℕ) (e : ∀ i, K.Map (Fin (k i)) Unit), Tendsto (fun i => k i * (M.unit * (α i).area)) 𝒰 (𝓝 1) ∧ IsChart v 𝒜 M α L e := by
  refine (h.charts fun _ => ⟨m, rfl⟩).imp fun t k => ⟨k.1, fun α thin => ?_⟩
  obtain ⟨L, k, e, l, w, lim, jet, mem, gen⟩ := k.2 α thin
  refine ⟨L, k, e, lim, l, w, fun i => ⟨(jet i).1, (jet i).2⟩, fun s => mem ⟨_, s, graph_section ..⟩, fun {Λ f} l' neg m => ?_⟩
  obtain ⟨r, y, sec, onto⟩ := gen (-𝒜.width Λ) (by simpa using neg)
  choose c s q using fun j => (sec j).1
  refine ⟨r, c, s, ?_⟩
  rw [← funext fun j => Op.graph_inj.1 ((q j).trans (graph_section ..).symm)]
  refine Rows.spans_of_row L l' (fun _ => 𝒜.isLine_one) (fun j => mem (sec j).1) m fun N lN a b map => (Rows.row_le_vol map).trans_eq (.symm ?_)
  simpa [Rows.row, 𝒜.width_mul, add_comm] using onto N (Rows.isLine_mul lN l) b

theorem exists_spare {R : Type} [MeanField R] (H : Host R) {ε : ℝ} (p : 0 < ε) : ∃ Λ, H.IsLine Λ ∧ (∀ k, H.width Λ k < 0) ∧ ∃ h ∈ H.Hom Λ 1,
    ∀ {r} (b : Fin r → R), (∀ j, b j ∈ H.Hom Λ 1) → ∃ ι, IsUnit (h * ι) ∧ h * ι ∈ H.S (both ε) ∧ ∀ j, b j * ι ∈ H.S (both ε) := by
  obtain ⟨C, c, g⟩ := H.exists_good
  obtain ⟨Λ, l, w⟩ := H.exists_line' (both (-(ε / C)))
  have pos : (-H.width Λ).Pos := fun _ => by simpa [w] using div_pos p c
  obtain ⟨ι, u, y, d, m⟩ := (g _ (div_pos p c) (-H.width Λ) fun _ => by simp [w]).exists_right l pos
  rw [mul_div_cancel₀ _ c.ne'] at m
  obtain ⟨h, i, v⟩ := H.exists_unit' l H.isLine_one fun i => by simpa using (pos i).le
  refine ⟨Λ, l, fun k => neg_pos.1 (pos k), h, i, fun b k => ?_⟩
  obtain ⟨g, fix, ap⟩ := d.exists_copy (h, b)
  have form {h} (i : h ∈ H.Hom Λ 1) (a : g • h ⫫ y) : h * g⁻¹ • ι ∈ H.S (both ε) := by
    simpa using H.smul_mem g⁻¹ (m _ a (by simpa [fix] using H.smul_hom g i))
  exact ⟨_, v.mul (u.map (MulSemiringAction.toRingHom _ _ g⁻¹)), form i (prod_apart.1 ap).1, fun j => form (k j) ((prod_apart.1 ap).2.apply j)⟩

variable [V.Generating] {φ : Mapped T v} {h} {erg : T.Ergodic} {Φ : Width →L[ℝ] Width}

theorem Pulls.exists_jets (pull : Pulls φ h erg Φ) (p : Probe Y 𝒰) (ample : D.Ample) (m : M ∈ v.frames) (d : Disjoint M.sites (.range p.z)) :
    ∃ t : ℕ → Set (Cell G), (∀ i, t i ∈ G.thin) ∧ ∀ α : ℕ → Cell G, (∀ i, α i ∈ t i) → ∃ (k : ℕ → ℕ) (e : ∀ i, K.Map (Fin (k i)) Unit),
      Tendsto (fun i => k i * (M.unit * (α i).area)) 𝒰 (𝓝 1) ∧ (∀ i, IsJet v M (α i) (e i)) ∧ (∀ i, On (Set.range p.z)ᶜ (e i).graph) ∧ ∃ q, IsUnit q ∧ q ⫫ p.z ∧
        (p.act q).image (⨆ c : {c : ∀ i, K.Map Unit (Fin (k i)) // IsSection v M c ∧ ∀ i, On (Set.range p.z)ᶜ (c i).graph},
          ulim 𝒰 fun i => (diag _ ((φ.val.onMap (e i)).comp (c.1 i))).image (probe Y p.set D).range) = p.frame (D + poles n (Φ M.width)) := by
  refine (exists_isChart h m).imp fun t k => ⟨k.1, fun α thin => ?_⟩
  have sites : (Subtype.val : M.sites → Site) ⫫ p.z := Lies.apart ⟨_, le_rfl, M.countable, fun g h => funext fun s => h s s.2⟩ p.z.lies d
  obtain ⟨L, k, e, lim, chart⟩ := k.2 α thin
  obtain ⟨L, e, chart, a, b⟩ := chart.exists_apart d
  obtain ⟨q, u, d, onto⟩ := pull.exists_onto p ample M.width_pos chart.line (funext fun _ => congrFun chart.width _) a
  refine ⟨k, e, lim, chart.jet, on_of_apart b, q, u, d, .trans (congrArg _ ?_) onto⟩
  have move {c} {g : Laurent.Sym} (s : IsSection v M c) (fix : g • e = e) : g • φ.pull (section' 𝒰 e c) = φ.pull (section' 𝒰 e (g • c)) := by
    rw [← φ.dominant.pull_smul g (h.field (chart.mem s)), smul_section, fix]
  have act {c} (s : IsSection v M c) (o : ∀ i, On (Set.range p.z)ᶜ (c i).graph) : φ.pull (section' 𝒰 e c) ⫫ p.z ∧
      (p.act (φ.pull (section' 𝒰 e c))).image (p.frame D) = ulim 𝒰 fun i => (diag _ ((φ.val.onMap (e i)).comp (c i))).image (probe Y p.set D).range := by
    obtain ⟨S, l, u, on⟩ := On.exists_countable_family o
    have a : c ⫫ p.z := .symm (Laurent.Frame.apart_iff.2 ⟨S, l, u, fun g h => funext fun i => smul_graph_ext ((graph_smul ..).trans (On.fixed (on i) h))⟩)
    replace a : φ.pull (section' 𝒰 e c) ⫫ p.z := b.of₂ a fun g x y => by rw [move s x, y]
    have x i : (v.field.toClass ⊓ On Y.sitesᶜ).HasMap (e i) := ⟨(chart.jet i).field, On.mono (on_of_apart b i) (Set.compl_subset_compl.2 p.le)⟩
    have y i : (v.field.toClass ⊓ On Y.sitesᶜ).HasMap (c i) := ⟨v.const_le (s i).1, On.mono (o i) (Set.compl_subset_compl.2 p.le)⟩
    rw [p.act_pull φ (fun i => (x i).comp (y i)) (graph_section ..) a, Probe.frame, image_ultralimitMap]
    simp only [φ.val.onMap_comp (x _) (y _), φ.val.onMap_eq_self (y _) (φ.val_const (s _).1 (y _).2), a, and_self]
  refine le_antisymm (iSup_le fun ⟨c, s, o⟩ => (act s o).2.ge.trans (le_products ((φ.mem_hom h).2 ⟨_, chart.mem s, rfl⟩) (act s o).1))
    (iSup_le fun ⟨x, m, _⟩ => p.image_le_of_span fun ε pos =>
      ⟨_, inferInstance, _, (fun c => φ.pull (section' 𝒰 e c)) '' {c | IsSection v M c}, sites.prod b, ?_, ?_⟩)
  · have k {c} {g : Laurent.Sym} (s : IsSection v M c) (fix : g • ((Subtype.val : M.sites → Site), e) = (Subtype.val, e)) :=
      And.intro (s.smul (g := g) fun s m => congrFun (congrArg Prod.fst fix) ⟨s, m⟩) (move (g := g) s (congrArg Prod.snd fix))
    rintro _ ⟨c, s, rfl⟩ g fix a
    obtain ⟨s, q⟩ := k s fix
    rw [q] at a ⊢
    obtain ⟨f, fix, a⟩ := (a.prod (sites.prod b)).exists_copy (g • c)
    obtain ⟨s, q⟩ := k s (congrArg Prod.snd fix)
    rw [show φ.pull _ = _ from (congrArg Prod.fst fix).symm.trans q, (act s (on_of_apart a)).2]
    exact le_iSup_of_le ⟨_, s, on_of_apart a⟩ le_rfl
  obtain ⟨Λ, l, neg, y, my, spare⟩ := exists_spare (φ.host h erg) pos
  obtain ⟨f, mf, eq⟩ := (φ.mem_hom h).1 ((φ.data h).comp m my)
  obtain ⟨r, c, s, b, m, rfl⟩ := chart.spans l (neg ·.2) mf
  obtain ⟨ι, u, form, forms⟩ := spare _ fun j => (φ.mem_hom h).2 ⟨_, m j, rfl⟩
  refine ⟨_, form, by simp [norm_unit u, pos.le], ?_⟩
  rw [← mul_assoc, ← eq, Mapped.pull, φ.dominant.pull_sum fun j => mul_mem (h.field (chart.mem (s j))) (h.field (m j)), Finset.sum_mul]
  refine sum_mem fun j _ => ?_
  rw [φ.dominant.pull_mul (h.field (chart.mem (s j))) (h.field (m j)), mul_assoc]
  exact Submodule.mul_mem_mul (Submodule.subset_span ⟨_, s j, rfl⟩) (forms j)

end

end SteinbergForms.Cover.Lengths

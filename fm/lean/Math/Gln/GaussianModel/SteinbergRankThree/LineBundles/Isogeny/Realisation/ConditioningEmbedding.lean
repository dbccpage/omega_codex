import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.OperatorMatrixRank
import Gln.GaussianModel.MaassForms.HardSubspace.Charges.SeparatingSubspaces.Main
import Gln.GaussianModel.MaassForms.HardSubspace.Existence
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.MergingSites
noncomputable section
namespace SteinbergRankThree.Isogeny.World
open GaussianFoundations GaussianFoundations.Laurent GaussianFoundations.Integers Maass
open GaussianFoundations.Motives.Split (End Size size_zero)
variable {L L' : Lin} {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] {ι : Type} [Finite ι]

def opsIn (P : Class L) : Subring (Op L) := (P.subring Unit).comap asEnd.toRingHom

theorem mem_opsIn {P : Class L} {x} : x ∈ opsIn P ↔ P x.graph := by rw [← graph_asEnd]; rfl

variable [World L] [World L']

def Finitely : Class L where
  Mem X := Neutral X ∧ ∃ I : Finset Site, On I X
  top := ⟨Neutral.top, ∅, Class.top _⟩
  inf := fun ⟨n, I, o⟩ ⟨m, J, p⟩ => ⟨Neutral.inf n m, I ∪ J, by rw [Finset.coe_union]; sites⟩
  map := .imp Neutral.map (.imp fun _ => Class.map _)
  comap := .imp Neutral.comap (.imp fun _ => Class.comap _)

theorem on_carry (C : First.Carry L L') {f} (t : First.Tame f) {S} : On S f.graph → On S (C.op f).graph :=
  fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g h => C.perm g t (e g h)⟩

def carryFields (C : First.Carry L L') {τ} (W : AllFields τ L) : AllFields τ L' := ⟨fun i => C.wide (W.wide i), W.unit_wide, fun i f => by
  rw [← W.restrict_wide]; exact Wide.ext rfl fun _ => (Finsupp.apply_linearCombination ℝ C.div (W.wide i).div _).symm⟩

variable [Large L]

theorem constants_rich : (constants L).Rich := Integers.rich le_rfl

theorem exists_gather (I : Finset Site) {t} (n : t ∉ I) {X : L.Sub ι} (x : Neutral X) :
    ∃ φ : Emb L L, (∀ {ι : Type} [Finite ι] {Y : L.Sub ι}, On I Y → φ Y = Y) ∧ Neutral (φ X) ∧ On ↑(insert t I) (φ X) := by
  obtain ⟨Θ, m, o, p, h⟩ := RankTwoForms.exists_merge (fun _ : Unit => X) I.countable_toSet n
  exact ⟨turnEmb p, fun y => turnEmb_of_indep p ⟨_, y, o⟩, by rw [turnEmb_apply, Finset.coe_insert]; exact ⟨Neutral.turn m x, h ()⟩⟩

theorem exists_factor {f : L.Map α β} {g : L.Map γ δ} (h : Finitely.HasMap f) (k : Finitely.HasMap g) (l : rk f.range ≤ rk g.range) :
    ∃ (u : L.Map δ β) (v : L.Map α γ), Finitely.HasMap u ∧ Finitely.HasMap v ∧ u.comp (g.comp v) = f := by
  obtain ⟨⟨(h : Neutral.HasMap f), I, o⟩, (k : Neutral.HasMap g), J, p⟩ := And.intro h k
  obtain ⟨D, d, i⟩ := constants_rich.exists_isCompl (X := g.ker) (le_baseConstantPart (k.preimage Neutral.bot))
  obtain ⟨F, n, -, le, r⟩ := constants_rich.exists_between (constants L).bot d bot_le (t := rk f.range) (by simp) (by linarith [rk_add_of_isCompl i, g.rk_ker_add_range])
  obtain ⟨v, nv, ker, rfl⟩ := constants_rich.exists_map (h.preimage Neutral.bot) n (r ▸ f.rk_ker_add_range)
  obtain ⟨u, nu, sub, -⟩ := constants_rich.exists_extension (((k.comp nv).pair h).image Neutral.top) <| bot_unique fun y m => open Lin.Map in by
    obtain ⟨x, -, e⟩ := mem_image.1 (mem_comap_inr.1 m)
    obtain ⟨a, rfl⟩ := Sum.elim_eq_iff.1 ((pair_apply ..).symm.trans e)
    exact mem_preimage.1 (ker.le (mem_preimage.2 (i.inf_eq_bot.le ⟨mem_preimage.2 a, le (mem_image.2 ⟨x, trivial, rfl⟩)⟩)))
  have e : u.comp (g.comp v) = f := Lin.Map.ext fun x => by simpa using Lin.Map.mem_graph.1 (sub (Lin.Map.mem_image.2 ⟨x, trivial, rfl⟩))
  obtain ⟨t, n⟩ := (I ∪ J).exists_notMem
  obtain ⟨φ, fix, a, b⟩ := exists_gather _ n (Neutral.prod nu nv)
  have m : Finitely _ := ⟨a, _, b⟩
  refine ⟨φ.onMap u, φ.onMap v, by simpa using! Finitely.map (f := .fst) m, by simpa using! Finitely.map (f := .snd) m, Lin.Map.graph_injective ?_⟩
  rw [← fix (On.mono o (by simp)), ← e]
  simp only [Lin.Map.graph_comp, ← Hom.map_graph, Hom.map_relComp, fix (On.mono p (by simp))]

theorem matrixRank_map_ringHom (b : opsIn (Finitely : Class L) →+* Op L') (M : Matrix α β _) : marking₂ (M.map b) = marking₂ (M.map (Subring.subtype _)) := by
  have mono {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] (M : Matrix α β _) (N : Matrix γ δ _)
      (l : marking₂ (M.map (Subring.subtype _)) ≤ marking₂ (N.map (Subring.subtype _))) : marking₂ (M.map b) ≤ marking₂ (N.map b) := by
    obtain ⟨u, v, x, y, e⟩ := exists_factor (hasMap_matMap fun i j => mem_opsIn.1 (M i j).2) (hasMap_matMap fun i j => mem_opsIn.1 (N i j).2) l
    obtain ⟨⟨U, rfl, p⟩, V, rfl, q⟩ := And.intro (exists_matMap x) (exists_matMap y)
    let U' : Matrix α γ (opsIn (Finitely : Class L)) := .of fun i j => ⟨_, mem_opsIn.2 (p i j)⟩
    let V' : Matrix δ β (opsIn (Finitely : Class L)) := .of fun i j => ⟨_, mem_opsIn.2 (q i j)⟩
    obtain rfl : U' * N * V' = M := Matrix.map_injective (Subring.subtype_injective _) (matMap_injective (by simp only [Matrix.map_mul, matMap_mul]; exact e))
    simp only [Matrix.map_mul]; apply matrixRank_mul_le
  have le (p q : ℕ) := mono (copies (Fin q) M) (1 : Matrix (Fin p) (Fin p) _)
  have ge (p q : ℕ) := mono (1 : Matrix (Fin p) (Fin p) _) (copies (Fin q) M)
  simp only [copies_map, matrixRank_copies, Matrix.map_one, map_zero, map_one, matrixRank_one, Nat.card_fin] at le ge
  have between {x y : ℝ} (z : 0 ≤ x) (l : x < y) : ∃ p q : ℕ, q * x < p ∧ p < q * y := by
    obtain ⟨q, h⟩ := exists_nat_gt (1 / (y - x))
    rw [div_lt_iff₀ (by linarith)] at h
    exact ⟨⌊q * x⌋₊ + 1, q, by simpa using Nat.lt_floor_add_one _, by push_cast; linarith [Nat.floor_le (a := q * x) (by positivity)]⟩
  refine le_antisymm (not_lt.1 fun l => ?_) (not_lt.1 fun l => ?_) <;> obtain ⟨p, q, x, y⟩ := between (matrixRank_nonneg _) l
  exacts [(le p q x.le).not_gt y, (ge p q y.le).not_gt x]

theorem mem_of_ops {Q : Class L} {I : Finset Site} {t} (n : t ∉ I) {X : L.Sub ι} (x : Neutral X) (o : On I X)
    (h : ∀ a : Op L, Neutral a.graph → On ↑(insert t I) a.graph → Q a.graph) : Q X := by
  have := Fintype.ofFinite ι
  obtain ⟨D, d, i⟩ := constants_rich.exists_isCompl (X := X) (le_baseConstantPart x)
  obtain ⟨v, m, -, rfl⟩ := constants_rich.exists_map d x (by linarith [rk_add_of_isCompl i])
  obtain ⟨φ, fix, m⟩ := exists_gather I n m
  obtain ⟨M, e, m⟩ := exists_matMap (P := Neutral ⊓ On ↑(insert t I)) (f := φ.onMap v) (by rw [Hom.map_graph] at m; exact m)
  rw [← fix o, φ.map_image, ← e, φ.map_top]
  exact (hasMap_matMap fun a b => h _ (m a b).1 (m a b).2).image Q.top

theorem exists_pEmb (C : First.Carry L L') : ∃ φ : PartialRankEmbedding (Finitely : Class L) L',
    ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, Finitely X → Neutral (φ X) ∧ ∀ {S}, On S X → On S (φ X) := by
  have size (a : opsIn (Finitely : Class L)) : Size (asEnd a.1) 0 := size_zero.2 a.2.1
  have tame (a : opsIn (Finitely : Class L)) : First.Tame (asEnd a.1) := a.2.2.imp fun _ o => ⟨0, o, size a⟩
  let b : opsIn (Finitely : Class L) →+* Op L' := asEnd.symm.toRingHom.comp
    (.mk' ⟨⟨fun a => C.op (asEnd a.1), C.one⟩, fun a b => C.mul (tame a) (tame b)⟩ fun a b => C.add (tame a) (tame b))
  obtain ⟨m, r⟩ := exists_matching (Subring.subtype _) b fun M => add_right_cancel ((rk_null_add_matrixRank ((Matrix.of M).map b)).trans
    (matrixRank_map_ringHom b (.of M) ▸ (rk_null_add_matrixRank ((Matrix.of M).map (Subring.subtype _))).symm))
  let R (Q : Class L') : Class L := ⟨fun X => ∃ Y, m.Rel X Y ∧ Q Y, ⟨_, m.top, Q.top⟩, fun ⟨_, a, b⟩ ⟨_, c, d⟩ => ⟨_, m.inf a c, Q.inf b d⟩,
    fun ⟨_, a, b⟩ => ⟨_, m.map _ a, Q.map b⟩, fun ⟨_, a, b⟩ => ⟨_, m.comap _ a, Q.comap b⟩⟩
  have key {ι : Type} [Finite ι] {X : L.Sub ι} {I : Finset Site} {t} (n : t ∉ I) (x : Neutral X) (o : On I X) : R (Neutral ⊓ On ↑(insert t I)) X :=
    mem_of_ops n x o fun a x o => ⟨_, r ⟨a, mem_opsIn.2 ⟨x, _, o⟩⟩, (congrArg _ (graph_asEnd_symm _)).mpr
      ⟨size_zero.1 (map_zero C.div ▸ C.size (tame _) (size _)), on_carry C (tame _) (by rwa [graph_asEnd])⟩⟩
  obtain ⟨φ, e⟩ := m.exists_pEmb (P := Finitely) fun _ _ _ ⟨x, I, o⟩ => (key I.exists_notMem.choose_spec x o).imp fun _ => And.left
  replace key {ι : Type} [Finite ι] {X : L.Sub ι} {I : Finset Site} {t} (n : t ∉ I) (x : Neutral X) (o : On I X) : (Neutral ⊓ On ↑(insert t I)) (φ X) :=
    let ⟨_, r, h⟩ := key n x o; e r ▸ h
  refine ⟨φ, fun {_ _ X} ⟨x, I, o⟩ => ⟨(key I.exists_notMem.choose_spec x o).1, fun {S} p => ?_⟩⟩
  classical
  have q : On ↑(I.filter (· ∈ S)) X := On.mono (On.inter o p) (by grind)
  obtain ⟨s, a⟩ := I.exists_notMem
  obtain ⟨t, b⟩ := (insert s I).exists_notMem
  exact On.mono (On.inter (key (t := s) (by grind) x q).2 (key (t := t) (by grind) x q).2) (by grind)

theorem separating_carry (C : First.Carry L L') (h : HardSubspace₂.Separating (Neutral : Class L)) : HardSubspace₂.Separating (Neutral : Class L') := by
  obtain ⟨φ, k⟩ := exists_pEmb C
  obtain ⟨c, p, h⟩ := h
  refine ⟨c, p, fun J ε q => (h J ε q).mono fun n h j g => ?_⟩
  obtain ⟨X, x, h⟩ := h j g
  obtain ⟨ψ, -, a, b⟩ := exists_gather ∅ (Finset.notMem_empty (Classical.arbitrary _)) x
  have y : Finitely _ := ⟨a, _, b⟩
  have {κ : Type} [Finite κ] (g) : HardSubspace₂.moved (κ := κ) (φ (ψ X)) g = HardSubspace₂.moved X g := by
    rw [HardSubspace₂.moved, ← φ.map_right y, ← φ.map_map _ (Finitely.right y), φ.exc_apply_apply (Finitely.map (Finitely.right y)) (Finitely.right y),
      ← ψ.map_right, ← ψ.map_map, ψ.excess_hom_eq]; rfl
  exact ⟨_, (k y).1, by simpa only [this] using h⟩

open GaussianFoundations.Motives GaussianFoundations.Motives.Split in
theorem hasReadings_of_carry [h : HasReadings L] (C : First.Carry L L') : HasReadings L' := hasReadings fun ℓ _ I _ _ => by
  obtain ⟨φ, k⟩ := exists_pEmb C
  obtain ⟨R, -⟩ := h.sited ℓ I
  have g γ : Finitely.HasMap (R.gate γ).1.1 := let ⟨T, f, o⟩ := γ.2; ⟨(R.gate γ).2.1, (f.image R.site).toFinset, by simpa using R.on_gate o⟩
  have q c t : Finitely (R.q c t) := ⟨R.neutral_q c t, c.support.map R.site, by simpa using R.on_q c t⟩
  let i := (Finitely : Class L).emb
  have (c : I →₀ ℝ) : ∃ y : (Finitely : Class L).lin.SubspaceFlag, y.map (.ofEmb i) = R.q c := by
    choose y e using fun t => show ∃ Y, i Y = R.q c t from ⟨Finitely.toLin _ (q c t), rfl⟩
    obtain ⟨μ, l⟩ := (R.q c).exists_law
    exact ⟨⟨y, fun _ _ l => i.le_iff.1 (by simpa only [e] using (R.q c).antitone l), μ, l.1, l.2, fun t => (l.3 t).trans (congrArg rk (e t)).symm, l.4⟩, GaussianFoundations.Flag.ext e⟩
  choose y e using this
  have step c t : (y c).map (.ofEmb φ.toEmb) t = φ (R.q c t) := e c ▸ rfl
  exact ⟨{
    gate := toAut ⟨⟨fun γ => φ.onMap (R.gate γ).1.1, by simp⟩, fun γ δ => by simp only [map_mul]; exact φ.onMap_comp (g γ) (g δ)⟩
      fun γ => (congrArg _ (φ.graph_onMap (g γ))).mpr (k (g γ)).1
    q c := (y c).map (.ofEmb φ.toEmb)
    neutral_q c t := step c t ▸ (k (q c t)).1
    law_q c := by rw [(Flag.Map.isEmb_ofEmb _).law, ← (Flag.Map.isEmb_ofEmb i).law, e, R.law_q]
    pair_q c c' := by rw [(Flag.Map.isEmb_ofEmb _).pair, ← (Flag.Map.isEmb_ofEmb i).pair, e, e, R.pair_q]
    gate_q r := GaussianFoundations.Flag.ext fun t => by rw [Aut.smul_apply, step, step, ← R.gate_q r]; exact (φ.map_image (g _) (q ..)).symm
    site := R.site
    on_q c t := step c t ▸ (k (q c t)).2 (R.on_q c t)
    on_gate o := (congrArg _ (φ.graph_onMap (g _))).mpr ((k (g _)).2 (R.on_gate o)) }⟩

end SteinbergRankThree.Isogeny.World

import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.Points.DirectSum
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.Points.Flatness
import Gln.GaussianModel.SteinbergRankThree.Line.SmallSubfields.Existence

namespace SteinbergRankThree.Constants.Small
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Lin.Sub Filter Points
open RankTwoForms (IsPart finitary)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {ι κ : Type} [Finite ι] [Finite κ] {A B : L.Sub ι} {S : Set Site}
  {n w : ℕ} {m ε δ : ℝ} {Γ : L.Sub (Fin w × ι)} {K : L.Sub (Fin w)} {P : SubField L}

variable (N) in
structure Sums (S : Set Site) (n : ℕ) (m ε : ℝ) (Γ : L.Sub (Fin w × ι)) (K : L.Sub (Fin w)) (A : L.Sub ι) : Prop where
  mem : N.field A
  kernel : N.field K
  neutral : Neutral Γ
  on : On S A
  off : On Sᶜ K
  presents {z : Fin (n + 1) → Z} : Spread z → Presents Sᶜ m ε Γ (fun a => N.act (z a) K) fun a => N.act (z a) A

variable (Z n) in
theorem exists_spread_tuple : ∃ z : Fin (n + 1) → Z, Spread z :=
  have ⟨u, _, far⟩ := Rules.exists_spread (Z := Z) (.of_forall fun _ => trivial); ⟨(u ·), far.comp_of_injective Fin.val_injective⟩

namespace Sums
variable (h : Sums N S n m ε Γ K A)
include h

theorem image (φ : Emb L L) (mem : ∀ {ι : Type} [Finite ι] {X : L.Sub ι}, N.field X → N.field (φ X))
    (act : ∀ {ι : Type} [Finite ι] (z) {X : L.Sub ι}, N.field X → N.act z (φ X) = φ (N.act z X)) (g : Neutral (φ Γ)) {T} (a : On T (φ A))
    (k : On Tᶜ (φ K)) : Sums N T n m ε (φ Γ) (φ K) (φ A) := by
  refine ⟨mem h.mem, mem h.kernel, g, a, k, fun s => ?_⟩
  simp only [act _ h.mem, act _ h.kernel]
  exact (h.presents s).image φ (fun _ => act _ h.kernel ▸ N.act.on _ (mem h.kernel) k) fun _ => act _ h.mem ▸ N.act.on _ (mem h.mem) (by simpa)

theorem copy (g) {T} (a : On T (perm g A)) (k : On Tᶜ (perm g K)) : Sums N T n m ε (perm g Γ) (perm g K) (perm g A) :=
  h.image (perm g) (N.field.perm_mem g) (fun z _ => (N.act z).map_perm g) ((neutral_perm g).2 h.neutral) a k

end Sums

variable (N) in
def Served (P : SubField L) (ε : ℝ) (A : L.Sub ι) : Prop := ∃ (S : _) (n w : ℕ) (m Γ : _) (K : L.Sub (Fin w)), P K ∧ Sums N S n m ε Γ K A

namespace Served
variable (h : Served N P ε A)
include h

theorem mono {Q : SubField L} (l : P ≤ Q) (e : ε ≤ δ) : Served N Q δ A :=
  have ⟨S, n, w, m, Γ, K, k, h⟩ := h
  ⟨S, n, w, m, Γ, K, l k, { h with presents := fun s => { h.presents s with near := (h.presents s).near.trans (by gcongr) } }⟩

theorem exists_sums (s : S.Countable) (o : On S A) : ∃ (n w : ℕ) (m Γ : _) (K : L.Sub (Fin w)), P K ∧ Sums N S n m ε Γ K A := by
  obtain ⟨U, n, w, m, Γ, K, k, h⟩ := h
  obtain ⟨U, V, u, v, d, a, b⟩ := (On.indep_compl h.on h.off).exists_countable
  obtain ⟨g, fix, apart⟩ := GaussianFoundations.exists_copy u v s d
  have e := On.fixed a fix
  exact ⟨n, w, m, _, _, P.perm_mem g k, e ▸ h.copy g (e.symm ▸ o) (On.compl (On.image b g) apart)⟩

theorem copy (g) : Served N P ε (perm g A) :=
  have ⟨_, n, w, m, _, _, k, h⟩ := h
  ⟨_, n, w, m, _, _, P.perm_mem g k, h.copy g (On.image h.on g) (g.image_compl _ ▸ On.image h.off g)⟩

theorem of_near (b : N.field B) (d : dist B A ≤ δ) : Served N P (ε + δ) B := by
  obtain ⟨S, s, o, o'⟩ := Site.exists_large ((eventually_on A).and (eventually_on B))
  obtain ⟨n, w, m, Γ, K, k, h⟩ := h.exists_sums s o
  exact ⟨S, n, w, m, Γ, K, k, b, h.kernel, h.neutral, o', h.off, fun s => (h.presents s).of_near (fun _ => N.act.on _ b (by simpa))
    fun _ => ((N.act _).dist_eq h.mem b).trans_le (dist_comm B A ▸ d)⟩

theorem map_inf (b : Neutral B) (f : Mat ι κ) : Served N P ε ((A ⊓ B).map f) := by
  obtain ⟨S, s, o, o'⟩ := Site.exists_large ((eventually_on A).and (eventually_on B))
  obtain ⟨n, w, m, Γ, K, k, h⟩ := h.exists_sums s o
  have mem := N.field.inf h.mem (N.act.constants_le b)
  refine ⟨S, n, w, m, (Γ ⊓ B.right _).map (f.right _), K, k, N.field.map mem, h.kernel, Neutral.map (Neutral.inf h.neutral (Neutral.right b)),
    (On _).map ((On _).inf o o'), h.off, fun s => ?_⟩
  simp only [(N.act _).map_map f mem, (N.act _).map_inf h.mem (N.act.constants_le b), N.act.const _ b]
  exact ((h.presents s).inf_const (by simpa)).map_mat f

end Served

variable [HasCopies L] (N)

theorem exists_kernel (a : N.field A) (s : S.Countable) (e : 0 < ε) :
    ∃ (T : Set Site) (n w : ℕ) (m : ℝ) (Γ : L.Sub (Fin w × ι)) (K : _), Disjoint S T ∧ Neutral Γ ∧ N.field K ∧
      ∀ z : Fin (n + 1) → Z, Spread z → Presents T m ε Γ (fun a => N.act (z a) K) fun a => N.act (z a) A := by
  obtain ⟨L', _, _, _, ⟨R⟩⟩ := CoversAreCurves.out N
  obtain ⟨T, n, w, m, Γ, K, -, d, neutral, k, h⟩ := exists_presents_alg R.curve (R.alg a) s e
  have := R.ext.neBot_copies R.keeps R.swaps
  have dom := R.ext.eventually_forall_dom (R.curve.continuous_tr K)
  have mem := R.ext.above_iff.1 (R.alg_le_above k)
  have tr : ∀ᶠ c : Copy L' L in R.ext.copies, ∀ u, c (R.curve.tr u K) = N.act u (c K) := eventually_closed
    ((dom.and mem).mono fun c h => isClosed_eq (c.emb.continuous h.1 (R.curve.continuous_tr K)) (N.act.continuous h.2)) (R.eventually_tr k)
  obtain ⟨c, dom, mem, tr, g, dom', fix⟩ := (dom.and <| mem.and <| tr.and <| (R.ext.eventually_dom Γ).and <|
    (R.ext.eventually_forall_dom (R.curve.continuous_tr (R.ext A))).and (R.ext.eventually_forall_fix (N.act.continuous a))).exists
  refine ⟨T, n, w, m, c Γ, c K, d, c.neutral g neutral, mem, fun z spread => ?_⟩
  have : Presents T m ε (c Γ) (fun a => c (R.curve.tr (z a) K)) fun a => c (R.curve.tr (z a) (R.ext A)) :=
    (h z spread).map (Absolute.copyEmb c) g (fun _ => dom _) fun _ => dom' _
  simpa only [tr, R.tr_ext a, fix] using this

theorem exists_served (a : N.field A) (f : finitary A) (e : 0 < ε) : ∃ P ≤ N.field, IsPart P ∧ Served N P ε A := by
  obtain ⟨S, s, o⟩ := f
  obtain ⟨T, n, w, m, Γ, K, d, neutral, k, h⟩ := exists_kernel N a s.countable e
  have off : On Sᶜ K := by
    obtain ⟨z, s⟩ := exists_spread_tuple Z n
    simpa [k, N.act.one_apply] using On.compl (N.act.on (z 0)⁻¹ (N.act.mem _ k) ((h z s).on 0)) d
  have sums : Sums N S n m ε Γ K A := ⟨a, k, neutral, o, off, fun s =>
    (h _ s).image (.id L) (fun _ => N.act.on _ k off) fun _ => N.act.on _ a (by simpa)⟩
  obtain ⟨t, new⟩ := s.exists_notMem
  obtain ⟨Φ, c, apart, p, merged⟩ := RankTwoForms.exists_merge (fun _ : Unit => K) s.countable new
  have fix := turnEmb_of_indep p (On.indep_compl o apart)
  refine ⟨.single (turn Φ K), SubField.single_le.2 (N.act.turn_mem c k), .single ⟨_, s.insert t, merged ()⟩, S, n, w, m, _, turnEmb p K,
    ?_, fix ▸ sums.image (turnEmb p) ?_ ?_ ?_ (fix.symm ▸ o) ?_⟩ <;> simp only [turnEmb_apply]
  exacts [SubField.single_le.1 le_rfl, N.act.turn_mem c, fun z _ => N.act.apply_turn z c, Neutral.turn c neutral, (On _).turn apart off]

theorem exists_generating_part : ∃ P ≤ N.field, IsPart P ∧ N.field ≤ constants L ⊔ P := by
  obtain ⟨A, a, -, -, gen⟩ := N.exists_generator
  obtain ⟨t⟩ : Nonempty Site := inferInstance
  obtain ⟨Φ, c, -, p, merged⟩ := RankTwoForms.exists_merge (fun _ : Unit => A) Set.countable_empty (Set.notMem_empty t)
  have b := N.act.turn_mem c a
  refine ⟨.gen (N.act · (turn Φ A)), SubField.gen_le.2 (N.act.mem · b), .of_separable (TopologicalSpace.isSeparable_range (N.act.continuous b))
    fun z => ⟨_, Set.finite_empty.insert t, N.act.on z b (merged ())⟩, gen.ge.trans (fieldOf_le.2 ⟨le_sup_left, fun z => ?_⟩)⟩
  have e : (unpack (packAlong Unit Φ) (N.act z (turn Φ A))).comap (.pull Prod.fst) = N.act z A := by
    rw [N.act.apply_turn z c a, turn, (p.along Unit).unpack_pack, show packBase Φ = ⊤ from rk_eq_card.1 (by simp [p.rk_base])]
    ext; simp
  exact e ▸ Class.comap _ (Class.unpack _ (Class.packAlong _ (SubField.sup_left (F := constants L) c))
    (SubField.sup_right (SubField.gen_self (N.act · (turn Φ A)) z)))

theorem exists_kernels : ∃ P ≤ N.field, IsPart P ∧ ∀ ⦃ι : Type⦄ [Finite ι] ⦃A : L.Sub ι⦄, N.field A → ∀ ε > 0, Served N P ε A := by
  obtain ⟨F, le, part, gen⟩ := exists_generating_part N
  obtain ⟨D, c, l, fin, dense⟩ := part.exists_dense
  have := c.members
  choose P inside part served using fun i : D.Members × ℕ => exists_served N (le (l i.1.2.2)) (fin i.1.2.2) (Nat.one_div_pos_of_nat (n := i.2))
  refine ⟨⨆ i, P i, iSup_le inside, .iSup part, fun ι _ A a ε e => ?_⟩
  have old {k} {A : L.Sub (Fin k)} (a : F A) : Served N (⨆ i, P i) (ε / 2) A := by
    obtain ⟨g, Y, y, d⟩ := dense a _ (half_pos (half_pos e))
    obtain ⟨n, small⟩ := exists_nat_one_div_lt (half_pos (half_pos e))
    exact (((served (⟨k, Y, y⟩, n)).copy g).of_near (le a) d.le).mono (le_iSup P _) (by linarith)
  rw [← F.gen_members] at gen
  obtain ⟨α, _, p, g, R, r, d⟩ := SubField.exists_expr (gen a) (half_pos e)
  refine add_halves ε ▸ (Served.map_inf ?_ r _).of_near a d.le
  have any {κ : Type} [Finite κ] {A : L.Sub κ} (a : F A) : Served N (⨆ i, P i) (ε / 2) A := by
    convert (old (F.reindex (e := Finite.equivFin κ) a)).map_inf Neutral.top (.pull (Finite.equivFin κ).symm.symm)
    rw [inf_top_eq, ← reindex_eq_map]; ext; simp
  exact any (F.comap (F.sigma fun a => F.perm_mem _ (g a).2.2))

end SteinbergRankThree.Constants.Small

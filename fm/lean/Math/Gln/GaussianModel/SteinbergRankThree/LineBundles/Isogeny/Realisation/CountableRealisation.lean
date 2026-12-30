import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Basic
import Gln.GaussianModel.Foundations.Nullstellensatz.Flat.MatrixTypes
import Gln.GaussianModel.Foundations.LargeExtensions.TransferFromExtension
import Gln.GaussianModel.MaassForms.RichFields.ExactIsomorphism
import Gln.GaussianModel.MaassForms.HardSubspace.Existence
noncomputable section
namespace SteinbergRankThree.Isogeny.World
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Filter Topology Maass
open GaussianFoundations.Nullstellensatz (toFin finMat toFin_inf toFin_map toFin_comap)
variable {K N Ω : Lin} [Ranked K] [Ranked N] {α : Type} [Finite α]

instance instCountableMatFin (m n : ℕ) : Countable (Mat (Fin m) (Fin n)) := Function.Surjective.countable (f := Mat.mk) fun f => ⟨f.row, rfl⟩

inductive Term : ℕ → Type
  | var (n k : ℕ) : Term n
  | top {n} : Term n
  | inf {n} : Term n → Term n → Term n
  | map {m n} : Mat (Fin m) (Fin n) → Term m → Term n
  | comap {m n} : Mat (Fin m) (Fin n) → Term n → Term m
  deriving Countable

abbrev Fam (K : Lin) := ∀ n, ℕ → K.Sub (Fin n)

@[simp] def Term.eval {K : Lin} (B : Fam K) : ∀ {n}, Term n → K.Sub (Fin n)
  | _, var n k => B n k
  | _, top => ⊤
  | _, inf e e' => e.eval B ⊓ e'.eval B
  | _, map f e => (e.eval B).map f
  | _, comap f e => (e.eval B).comap f

def ranks (B : Fam K) (e : Σ n, Term n) : ℝ := rk (e.2.eval B)

theorem ranks_map (φ : Emb N K) (B : Fam N) : (ranks fun n k => φ (B n k)) = ranks B := by
  have {n} (e : Term n) : (e.eval fun n k => φ (B n k)) = φ (e.eval B) := by induction e <;> simp [*]
  ext; simp [ranks, this]

def Realises (Ω K : Lin) [Ranked Ω] [Ranked K] : Prop := ∀ B : Fam K, ranks B ∈ Set.range (ranks (K := Ω))

theorem Realises.exists_part [Ranked Ω] (h : Realises Ω K) {J : Type} [Countable J] {σ : J → Type} [∀ j, Finite (σ j)] (X : ∀ j, K.Sub (σ j)) :
    ∃ (N : Lin) (_ : Ranked N) (i : Emb N K) (_ : Emb N Ω), ∀ j, ∃ Z, i Z = X j := by
  have (n : ℕ) := Set.countable_iff_exists_subset_range.1 ((Set.countable_range fun j => (⟨_, toFin (X j)⟩ : Σ n, K.Sub (Fin n))).preimage (sigma_mk_injective (i := n)))
  choose B all using this
  obtain ⟨B', h⟩ := h B
  let m : Matching K Ω := {
    Rel X Y := ∃ e : Term _, e.eval B = toFin X ∧ e.eval B' = toFin Y
    top := ⟨.top, rfl, rfl⟩
    inf := fun ⟨e, a⟩ ⟨e', b⟩ => ⟨e.inf e', by simp [toFin_inf, a, b]⟩
    map f _ _ := fun ⟨e, a⟩ => ⟨e.map (finMat f), by simp [toFin_map, a]⟩
    comap f _ _ := fun ⟨e, a⟩ => ⟨e.comap (finMat f), by simp [toFin_comap, a]⟩
    rk_eq := fun ⟨e, a⟩ => by simpa [ranks, a] using congrFun h ⟨_, e⟩ }
  obtain ⟨φ, -⟩ := m.exists_pEmb le_rfl
  refine ⟨_, _, m.dom.emb, φ.toEmb, fun j => ⟨m.dom.toLin (X j) ?_, rfl⟩⟩
  obtain ⟨k, e⟩ := all _ ⟨j, rfl⟩
  exact ⟨(B' _ k).reindex (Finite.equivFin _).symm, .var _ k, e, by ext; simp [toFin]⟩

theorem exists_subquot_emb (φ : Emb N K) (S : Subquot N α) (T : Subquot K α) (b : φ S.bot = T.bot) (t : φ S.top = T.top) :
    ∃ ψ : Emb S.lin T.lin, ∀ {ι : Type} [Finite ι] (Y : S.lin.Sub ι), T.lift (ψ Y) = φ (S.lift Y) := by
  have e {ι : Type} [Finite ι] (Y : S.lin.Sub ι) : T.lift (T.induce (φ (S.lift Y))) = φ (S.lift Y) :=
    T.lift_induce_of_le (by rw [← b, ← φ.map_right]; exact φ.mono (S.le_lift Y)) (by rw [← t, ← φ.map_right]; exact φ.mono (S.lift_le Y))
  refine ⟨⟨.mk' (fun Y => T.induce (φ (S.lift Y))) (fun _ _ => T.lift_inj.1 ?_) (fun _ _ => T.lift_inj.1 ?_) fun _ _ => T.lift_inj.1 ?_, fun Y => ?_⟩, e⟩
  · rw [e, T.lift_inf, e, e]; simp
  · rw [e, T.lift_map, e]; simp [S.lift_map, b]
  · rw [e, T.lift_comap, e]; simp [S.lift_comap, t]
  · exact (T.rk_eq (T.induce _)).trans (by simp [e, S.rk_eq, Subquot.size, ← b, ← t])

open Nullstellensatz.MatrixExtension (shift vis hid on_shift) in
theorem nonempty_emb [Tensor Ω] [Complete Ω] [IsRich Ω] (φ : Emb N Ω) (S : Subquot N α) : Nonempty (Emb S.lin Ω) := by
  have rich := rich_top (Ω := Ω)
  have s := S.size_pos
  obtain ⟨n, l⟩ := exists_nat_gt S.size⁻¹
  have n0 : (0 : ℝ) < n := (inv_pos.2 s).trans l
  obtain ⟨Q, -, -, -, e⟩ := rich.exists_between (show (⊤ : SubField Ω) (⊥ : Ω.Sub Unit) from trivial) trivial le_top (t := S.size⁻¹ / n)
    (by rw [rk_bot]; positivity) (by simpa using (div_le_one n0).2 l.le)
  let τ := (shift vis).comp φ
  let P := shift hid Q
  have r : Nat.card (Fin n) * rk P * S.size = 1 := by rw [Emb.rk_eq, e, Nat.card_fin]; field_simp
  have i {ι : Type} [Finite ι] (X : N.Sub ι) : Indep (τ X) P :=
    On.indep (on_shift _ (on_univ _)) (on_shift _ (on_univ _)) (by simp [Set.disjoint_left])
  obtain ⟨Ψ, -, h⟩ := rich.exists_graphIso (E' := (τ S.bot ⊓ P.pow α).right (Fin n)) (E := (τ S.top ⊓ P.pow α).right (Fin n)) (F' := (⊥ : Ω.Sub Unit))
    trivial trivial trivial trivial (by gcongr; exact S.lt.le) le_top (by simp only [rk_right, rk_inf_pow (i _), τ.rk_eq]; simp [Subquot.size] at r ⊢; linarith)
  exact (Nullstellensatz.Pieces.exists_emb τ S i r h.1 h.2 h.3 h.4).nonempty

theorem realises_of_closed [Tensor Ω] [Complete Ω] [IsRich Ω] (c : IsClosed (Set.range (ranks (K := Ω)))) (h : Derived Ω K) : Realises Ω K := by
  induction h with
  | refl => exact fun B => ⟨B, rfl⟩
  | emb _ φ h => exact fun B => ranks_map φ B ▸ h _
  | @subquot K _ α _ S _ h =>
    intro B
    obtain ⟨N, _, i, j, h⟩ := h.exists_part fun p : ℕ × ℕ => (S.bot.prod S.top).prod (S.lift (B p.1 p.2))
    choose Z e using h
    have b : i (((Z 0).map .fst).map .fst) = S.bot := by simp only [Hom.map_map, e, Lin.Sub.map_fst_prod]
    have t : i (((Z 0).map .fst).map .snd) = S.top := by simp only [Hom.map_map, e, Lin.Sub.map_fst_prod, Lin.Sub.map_snd_prod]
    let T : Subquot N α := ⟨_, _, by simpa only [lt_iff_le_not_ge, ← b, ← t, i.le_iff] using S.lt⟩
    obtain ⟨ψ, l⟩ := exists_subquot_emb i T S b t
    obtain ⟨χ⟩ := nonempty_emb j T
    refine ⟨_, (ranks_map χ fun n k => T.induce ((Z (n, k)).map .snd)).trans ?_⟩
    rw [← ranks_map ψ]; congr 1; funext n k
    rw [← S.lift_inj, l, T.lift_induce, i.map_sup, i.map_inf, i.map_right, i.map_right, b, t]; simp [e]
  | ultra _ Λ h =>
    intro B
    choose X e using fun n k => Λ.surjective (B n k)
    have {n} (t : Term n) : t.eval B = Λ.lim fun i => t.eval (X · · i) := by induction t <;> simp [*]
    exact c.mem_of_tendsto (tendsto_pi_nhds.2 fun t => by rw [ranks, this]; exact Λ.tendsto_rk _) (.of_forall fun i => h i (X · · i))

open Integers in
theorem realises {L : Lin} [World L] [Large L] (h : Derived (constants L).lin K) : Realises (constants L).lin K := by
  have : IsRich (constants L).lin := (Integers.rich le_rfl).isRich_lin
  refine realises_of_closed (IsSeqClosed.isClosed fun x τ m lim => ?_) h
  choose B e using m
  obtain ⟨L', _, ⟨Λ⟩⟩ := Limit.exists_power L
  have (n k : ℕ) : ∃ Y, Λ.To (fun j => (constants L).incl (B j n k)) Y :=
    let ⟨_, c, o⟩ := exists_on_family fun j => (constants L).incl (B j n k)
    Motives.Split.exists_to Λ.toEquivariantLimit c o fun _ => (constants L).incl_mem _
  choose Y t using this
  have := Λ.emb.neBot_copies Λ.keeps (Λ.hasSwaps_neutral fun _ => Large.swaps)
  obtain ⟨c, d⟩ := (eventually_countable_forall.2 fun n => eventually_countable_forall.2 fun k => Λ.emb.eventually_dom (Y n k)).exists
  choose Z z using fun n k => (constants L).exists_incl (c.neutral (d n k) ((t n k).neutral fun _ => (constants L).incl_mem _))
  have {n} (e : Term n) : ∃ Y, Λ.To (fun j => (constants L).incl (e.eval (B j))) Y ∧ c.dom Y ∧ (constants L).incl (e.eval Z) = c Y := by
    induction e with
    | var n k => exact ⟨_, t n k, d n k, z n k⟩
    | top => exact ⟨⊤, by simpa using Λ.to_top, c.dom.top, by simp⟩
    | inf _ _ h k => obtain ⟨⟨_, t, d, e⟩, _, t', d', e'⟩ := And.intro h k; exact ⟨_, by simpa using Λ.to_inf t t', c.dom.inf d d', by simp [e, e', c.emb.map_inf d d']⟩
    | map f _ h => obtain ⟨_, t, d, e⟩ := h; exact ⟨_, by simpa using Λ.to_map f t, c.dom.map (f := f) d, by simp [e, c.emb.map_map f d]⟩
    | comap f _ h => obtain ⟨_, t, d, e⟩ := h; exact ⟨_, by simpa using Λ.to_comap f t, c.dom.comap (f := f) d, by simp [e, c.emb.map_comap f d]⟩
  refine ⟨Z, tendsto_nhds_unique (tendsto_pi_nhds.2 fun s => ?_) (lim.mono_left Nat.hyperfilter_le_atTop)⟩
  obtain ⟨Y, t, d, z⟩ := this s.2
  rw [ranks, ← (constants L).incl.rk_eq, z, c.emb.rk_eq d]
  simpa [← e, ranks] using Λ.tendsto_rk t

end SteinbergRankThree.Isogeny.World

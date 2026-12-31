import Gln.GaussianModel.MaassForms.RemoteFields.Point.SingleElement

noncomputable section
namespace Maass.Remote
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Lin.Sub Equiv Set Filter Topology
variable {k K L Ω : Lin} {ι κ μ : Type} [Finite ι] [Finite κ] [Finite μ]

structure Summand (Y : k.Sub ι) (T : k.Sub κ) where
  s : Mat ι κ
  p : Mat κ ι
  inv {M : Type} [AddCommGroup M] (x : ι → M) : p.app (s.app x) = x
  le : Y ≤ T.comap s
  ge : T ≤ Y.comap p

namespace Summand
variable {Y Y' : k.Sub ι} {T : k.Sub κ} {V : k.Sub μ}

def trans (r : Summand Y T) (t : Summand T V) : Summand Y V :=
  ⟨t.s.comp r.s, r.p.comp t.p, by simp [t.inv, r.inv], fun _ m => by simpa using t.le (r.le m), fun _ m => by simpa using r.ge (t.ge m)⟩

def inl : Summand Y (Y.prod T) := ⟨.inl, .fst, by simp, fun _ m => by simpa, inf_le_left⟩
def inr : Summand T (Y.prod T) := ⟨.inr, .snd, by simp, fun _ m => by simpa, inf_le_right⟩
def reindex (e : ι ≃ κ) : Summand Y (Y.reindex e) := ⟨.pull e.symm, .pull e, by simp, fun _ m => by simpa, le_rfl⟩

theorem exists_family (P : Class k) : ∃ (I : Type) (𝒰 : Ultrafilter I) (n : I → ℕ) (T : ∀ i, k.Sub (Fin (n i))), (∀ i, P (T i)) ∧
    ∀ {ι : Type} [Finite ι] {Y : k.Sub ι}, P Y → ∀ᶠ i in 𝒰, Nonempty (Summand Y (T i)) := by
  let I := Σ n, {T : k.Sub (Fin n) // P T}
  have ex {ι : Type} [Finite ι] {Y : k.Sub ι} (y : P Y) : ∃ i : I, Nonempty (Summand Y i.2.1) := ⟨⟨_, _, P.reindex y⟩, ⟨reindex (Finite.equivFin ι)⟩⟩
  have : Nonempty I := ⟨⟨0, ⊤, P.top⟩⟩
  have : (⨅ i : I, 𝓟 {j : I | Nonempty (Summand i.2.1 j.2.1)}).NeBot := by
    refine iInf_neBot_of_directed' (fun i j => ?_) fun i => principal_neBot_iff.2 (ex i.2.2)
    obtain ⟨l, ⟨r⟩⟩ := ex (P.prod i.2.2 j.2.2)
    exact ⟨l, principal_mono.2 fun _ => .map (inl.trans r).trans, principal_mono.2 fun _ => .map (inr.trans r).trans⟩
  obtain ⟨𝒰, u⟩ := @Ultrafilter.exists_le _ _ this
  refine ⟨I, 𝒰, (·.1), (·.2.1), (·.2.2), fun y => ?_⟩
  obtain ⟨i, ⟨r⟩⟩ := ex y
  exact u (mem_iInf_of_mem i fun _ => Nonempty.map r.trans)

theorem comap_eq (r : Summand Y T) : T.comap r.s = Y := r.le.antisymm' fun x m => r.inv x ▸ r.ge m

variable [Tensor k] [Tensor K] [Tensor L] [Tensor Ω] {R S : Set Site} {e : SitedFieldEmbedding K L} {j : SitedFieldEmbedding L Ω} {c : SitedFieldEmbedding k Ω} {U : Spectator K R} {A : FlatPair e}
  {W : A.F.Ω.Sub κ} {g : Perm Site} (r : Summand Y T) (D : Degen j U A (c T) W)
include D

theorem both_perm (t : Summand V T) (f : ∀ s ∈ R, g s = s) :
    Both j A.M.j R (c Y) (A.τ (W.comap r.s)) (perm g (c V)) (perm g (A.τ (W.comap t.s))) := by
  simpa only [← Hom.map_comap, comap_eq] using (((D.joint.out g f).comap r.s).symm.comap t.s).symm

theorem both (t : Summand V T) : Both j A.M.j R (c Y) (A.τ (W.comap r.s)) (c V) (A.τ (W.comap t.s)) := by
  simpa only [perm_one] using r.both_perm D t (g := 1) fun _ _ => rfl

theorem rk_eq : rk (W.comap r.s) = rk Y := by
  refine le_antisymm ?_ (by simpa only [Emb.rk_eq] using (r.both D r).below.rk_le)
  have := D.joint.both.below.rk_map_le (by rw [Emb.rk_eq, D.rk_eq]) r.p
  simp only [← Hom.map_map, Emb.rk_eq] at this
  exact (rk_mono fun x m => Lin.Sub.mem_map.2 ⟨_, m, r.inv x⟩).trans (this.trans (rk_mono (map_le_iff.2 r.ge)))

theorem rk_eq' : rk (A.τ (W.comap r.s)) = rk (c Y) := by simp only [Emb.rk_eq, r.rk_eq D]

theorem le_comap (t : Summand V T) {f : Mat ι μ} (l : Y ≤ V.comap f) : W.comap r.s ≤ (W.comap t.s).comap f := by
  simpa only [← Hom.map_comap, Emb.le_iff, l, true_imp_iff] using ((t.both D r).comap f).symm.le (r.rk_eq' D)

theorem eq_perm (t : Summand Y' T) (f : ∀ s ∈ R, g s = s) (h : Y = perm g Y') : W.comap r.s = perm g (W.comap t.s) := by
  refine eq_of_le_of_rk_le ?_ (by rw [Emb.rk_eq, r.rk_eq D, t.rk_eq D, h, Emb.rk_eq])
  simpa only [← SitedFieldEmbedding.map_perm, Emb.le_iff, h.le, true_imp_iff] using (r.both_perm D t f).le (r.rk_eq' D)

theorem «on» (n : S.Countable) (o : On S Y) : On (S ∪ R) (W.comap r.s) := (on_iff (n.union U.countable)).2 fun _ f =>
  (r.eq_perm D r (fun s m => f s (.inr m)) (On.fixed o fun s m => f s (.inl m)).symm).symm

end Summand

variable [Tensor k] [Tensor K] [Tensor L] [Tensor Ω] [Complete k] [Complete K] [Complete L] [IsRich K] [IsRich L] {R : Set Site} {e : SitedFieldEmbedding K L}
  {j : SitedFieldEmbedding L Ω} {c : SitedFieldEmbedding k Ω} {b : SitedFieldEmbedding K k}

theorem FlatPair.exists_forall_rk_inf_eq (A : FlatPair e) : ∃ (B : FlatPair e) (σ : SitedFieldEmbedding B.F.Ω A.F.Ω), HasNoNewConstants B.F.j ∧ HasNoNewConstants B.M.j ∧
    σ.range = old A.F.j.range ∧ ∀ {ι : Type} [Finite ι] (X) (Z : L.Sub ι), rk (A.τ (σ X) ⊓ A.M.j Z) = rk (B.τ X ⊓ B.M.j Z) := by
  obtain ⟨F, σ, cF, rF, sF⟩ := Constants.exists_extension_hasNoNewConstants rich_top A.F.j
  obtain ⟨M, π, cM, rM, sM⟩ := Constants.exists_extension_hasNoNewConstants rich_top A.M.j
  have eF {ι : Type} [Finite ι] (X : K.Sub ι) : σ (F.j X) = A.F.j X := congr($cF X)
  have eM {ι : Type} [Finite ι] (X : L.Sub ι) : π (M.j X) = A.M.j X := congr($cM X)
  obtain ⟨τ, t⟩ := π.exists_lift (A.τ.comp σ) fun ι _ X =>
    rM ▸ auxiliaryOperator_mono ((SitedFieldEmbedding.range_le _).2 fun _ _ X => by simp [eF, A.comm_apply]) (sF.range_le_of_hasNoNewConstants (A.τ.comp σ) (SitedFieldEmbedding.range_self _ X))
  exact ⟨⟨F, M, τ, FlatTheory.of_comp σ (cF ▸ A.flat), SitedFieldEmbedding.ext fun _ _ X => π.eq_iff.1 (by simp [t, eF, eM, A.comm_apply])⟩, σ, sF, sM, rF,
    fun X Z => by rw [← π.rk_eq, Hom.map_inf, t, eM]; rfl⟩

theorem nonempty_flatDegeneration (U : Spectator K R) (same : HasNoNewConstants b) (comm : c.comp b = j.comp e)
    (h : ∀ (P : Spins) (Y), On (P.sites {0}) Y → NearlyFlat e j P (c Y)) : Nonempty (FlatDegeneration e j c R) := by
  obtain ⟨I, 𝒰, n, T, o, big⟩ := Summand.exists_family (On Rᶜ : Class k)
  choose A W D using fun i => exists_degen U same comm h (o i)
  have (ι : Type) [Finite ι] (Y : k.Sub ι) : ∃ X : ∀ i, (A i).F.Ω.Sub ι, HasLim X ∧ (∀ i, U.Stacks (A i).F.j (X i)) ∧
      (On Rᶜ Y → ∀ᶠ i in 𝒰, ∃ r : Summand Y ((T i).prod (⊤ : k.Sub Unit)), X i = (W i).comap r.s) := by
    classical
    obtain ⟨S, cS, y⟩ := exists_on Y
    refine ⟨fun i => (W i).comap (if r : Nonempty (Summand Y ((T i).prod (⊤ : k.Sub Unit))) then r.some.s else 0),
      .of_on (cS.union U.countable) fun i => ?_, fun i => (D i).stack.comap _, fun y => (big y).mono fun i r => ?_⟩
    · split
      · exact Summand.on _ (D i) cS y
      · convert Class.top (ι := ι) (On (S ∪ R)); ext; simp
    · exact ⟨_, congrArg (Lin.Sub.comap · (W i)) (dite_eq_left (r.map (·.trans .inl)))⟩
  choose d lim st sum using this
  have w (ι : Type) [Finite ι] (Y : k.Sub ι) (y : On Rᶜ Y) : old (FlatPair.uprod 𝒰 A).F.j.range (ulim 𝒰 (d ι Y)) := by
    refine (Spectator.Stacks.ulim 𝒰 (st ι Y)).old fun g f ε p => ?_
    obtain ⟨Θ, o, q, l⟩ := exists_turn_back (j := b) (X := Y) U.countable (le_baseConstants_of_swaps same trivial) f p
    refine ⟨Θ, lt_of_le_of_lt ?_ l⟩
    rw [← ultralimit_perm, SitedFieldEmbedding.ultralimit_apply, ← ultralimit_turn]
    refine dist_ultralimit_le ((sum ι Y y).mono fun i ⟨r, x⟩ => ?_)
    simpa only [x, ← (A i).comm_apply, ← show c (b Θ) = j (e Θ) from congr($comm Θ), ← SitedFieldEmbedding.map_perm, ← map_turn, Emb.dist_eq] using
      (r.both_perm (D i) r f).dist_turn_le U.countable (r.rk_eq' (D i)) (e.on o) (q.hom e.toHom)
  obtain ⟨B, σ, sF, sM, range, meet⟩ := (FlatPair.uprod 𝒰 A).exists_forall_rk_inf_eq
  have (ι : Type) [Finite ι] (Y : k.Sub ι) : ∃ X, On Rᶜ Y → σ X = ulim 𝒰 (d ι Y) := by
    by_cases y : On Rᶜ Y
    exacts [(σ.range_apply.1 (range ▸ w ι Y y)).imp fun _ h _ => h, ⟨⊤, (absurd · y)⟩]
  choose δ eq using this
  refine ⟨B, sF, sM, ⟨δ _, fun {ι} _ Y y => ?_, fun {ι κ} _ _ f Y V y v l => ?_⟩, fun {ι} _ Y g y f => σ.eq_iff.1 ?_, fun {ι} _ Y Z y z => ?_⟩
  · rw [← σ.rk_eq, eq ι Y y]
    exact rk_ultralimit_eq (tendsto_nhds_of_eventually_eq ((sum ι Y y).mono fun i ⟨r, x⟩ => x ▸ r.rk_eq (D i)))
  · rw [← σ.le_iff, Hom.map_comap, eq ι Y y, eq κ V v, ← ultralimit_comap]
    exact ultralimit_mono₄ (((sum ι Y y).and (sum κ V v)).mono fun i ⟨⟨r, x⟩, t, z⟩ => x ▸ z ▸ r.le_comap (D i) t l)
  · have v := off_perm y f
    rw [σ.map_perm, eq ι Y y, eq ι _ v, ← ultralimit_perm]
    exact ultralimit_congr₄ (((sum ι _ v).and (sum ι Y y)).mono fun i ⟨⟨r, x⟩, t, z⟩ => x ▸ z ▸ r.eq_perm (D i) t f rfl)
  · rw [← meet, eq ι Y y, SitedFieldEmbedding.uprod_ultralimit, SitedFieldEmbedding.ultralimit_apply, ← ultralimit_inf]
    exact le_rk_ultralimit ((sum ι Y y).mono fun i ⟨r, x⟩ => x ▸ (r.both (D i) r).below Z z)

instance degenerations : DegenerationLimit :=
  ⟨fun {_ K L _} _ _ _ _ _ _ _ _ _ _ _ _ _ c n rich se sb comm h =>
    have : IsRich K := ⟨rich⟩; have : IsRich L := ⟨se.rich rich⟩
    (nonempty_spectator (K := K) c n).elim fun U => nonempty_flatDegeneration U sb comm h⟩

end Maass.Remote

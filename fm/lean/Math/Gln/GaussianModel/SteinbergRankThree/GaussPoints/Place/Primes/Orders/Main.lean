import Gln.GaussianModel.SteinbergRankThree.GaussPoints.Place.Primes.Orders.ThetaCodeOrders
import Gln.GaussianModel.MaassForms.RemoteFields.Depth.Main

namespace SteinbergRankThree.Gauss.Primes
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Places GaussianFoundations.Integers Lin.Sub Maass Maass.Remote Filter Topology
open GaussianFoundations.Motives (RegularPlace)
open Maass.Reduction.ValuationRanks.Valuations

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {v : L.Place} {μ : Type} [Finite μ] {F : SubField L}

theorem exists_reduction (r : RegularPlace v) {l} (e : IsEnd l) : ∃ (k : Lin) (_ : Tensor k) (_ : Complete k) (x : Galois.Point L k),
    ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) (A), Tendsto (rkAt v · f A) l (𝓝 (rk ((x A).map f))) := by
  obtain ⟨k, _, _, x, h, -⟩ := Remote.Reductions.out (hyperfilter ℕ) (fun _ => v) (.of_forall fun _ => ⟨r, one_pos⟩) e
  exact ⟨k, ‹_›, ‹_›, x.after (udiag _ L), fun f A => by simpa [tendsto_const_nhds.limUnder_eq] using h f fun _ => A⟩

section
variable [HasCopies L] (v) (const : constants L ≤ F) (g : Mat μ Unit) {Y : L.Sub μ} (m : F Y)
include const m

theorem exists_aut_eq (full : Y.map g = ⊤) : ∃ τ : Aut L, F.HasMap τ.1 ∧ ∀ a ≥ 0, rkAt v a .snd τ.1.graph = rkAt v a g Y := by
  obtain ⟨e, n, h⟩ := exists_proj (A := Y ⊓ ker g) v (.of_le const) (F.inf m (F.comap F.bot))
  have mem {u} (k : u ∈ Y) : u - e u ∈ Y ⊓ e.ker := mem_inf.2 ⟨sub_mem k (mem_inf.1 (h.mem u)).1, by simp [h.fix (h.mem u)]⟩
  have kill (u) : g.app (e u) = 0 := by simpa using (mem_inf.1 (h.mem u)).2
  have inj {u} (k : u ∈ Y ⊓ e.ker) (z : g.app u = 0) : u = 0 := (h.fix (mem_inf.2 ⟨k.1, by simpa⟩)).symm.trans (by simpa using (mem_inf.1 k).2)
  have r := rk_exact g (Y ⊓ e.ker)
  rw [show Y ⊓ e.ker ⊓ ker g = ⊥ from le_bot_iff.1 fun u k => mem_bot.2 (inj k.1 (by simpa using (mem_inf.1 k).2)),
    show (Y ⊓ e.ker).map g = ⊤ from top_unique (full.ge.trans (by rintro _ ⟨u, k, rfl⟩; exact ⟨_, mem k, by simp [kill]⟩))] at r
  obtain ⟨i, q, mi, nq, int, -, k⟩ := exists_lattice (v := v) (A := Y ⊓ e.ker) (d := (1 : L.Map Unit Unit)) const (F.inf m (Class.HasMap.preimage n F.bot)) .one (by simpa using r.symm)
  have key {u} (y : u ∈ Y) := (k (q (u - e u)) _).2 ⟨mem y, by simp⟩
  obtain ⟨τ, t⟩ : IsUnit ((Lin.Map.ofMat g).comp i) := Lin.Map.isUnit_iff.2 ⟨(injective_iff_map_eq_zero _).2 fun y z => by
    have := (k y _).1 rfl; simpa [inj this.1 (by simpa using z), eq_comm] using this.2,
    fun y => by obtain ⟨u, y, rfl⟩ := full.ge (mem_top (x := y)); exact ⟨q (u - e u), by rw [Lin.Map.comp_apply, key y]; simp [kill]⟩⟩
  refine ⟨τ, t ▸ .comp (.ofMat g) mi, fun a p => t ▸ (rkAt_le_of_map (e := i.comp (.ofMat .fst)) p ?_ fun u y => ?_).antisymm
    (rkAt_le_of_map (e := (q.comp (1 - e)).pair (.ofMat g)) p ?_ fun u y => ?_)⟩
  · grw [pol_comp, int]; simp
  · exact ⟨by simpa using (mem_inf.1 ((k _ _).1 rfl).1).1, by simpa using Lin.Map.mem_graph.1 y⟩
  · grw [pol_pair, pol_comp, pol_one_sub h.pol]; simp [pol_neutral nq]
  · simpa [Lin.Map.mem_graph, -_root_.map_sub, key y] using (show g.app (u - e u) = g.app u by simp [kill])

theorem exists_aut_near : ∃ τ : Aut L, F.HasMap τ.1 ∧ ∀ a ≥ 0, rkAt v a .snd τ.1.graph ∈ Set.Icc (rkAt v a g Y) (rkAt v a g Y + (1 - rk (Y.map g))) := by
  obtain ⟨Q, q, h⟩ := exists_complements v Set.countable_empty
  obtain ⟨C, n, -, c⟩ := h (Y := val v (Y.map g)) (q (by simp)); replace c := isCompl_of_val c
  obtain ⟨τ, t, e⟩ := exists_aut_eq v const (g.comp .fst + .snd) (F.prod m (const n)) (top_unique (c.sup_eq_top.ge.trans (sup_le
    (by rintro _ ⟨u, k, rfl⟩; exact mem_map.2 ⟨Sum.elim u 0, by simpa [funext_iff]⟩) fun u k => mem_map.2 ⟨Sum.elim 0 u, by simpa⟩)))
  have r := rk_sup_add_inf (Y.map g) C; simp [c.sup_eq_top, c.inf_eq_bot] at r
  refine ⟨τ, t, fun a p => e a p ▸ ⟨rkAt_le_of .inl (by simp [funext_iff]), (rkAt_le_add_excess _ _ _ _ (Y.prod ⊥)).trans (add_le_add (rkAt_le_of .fst (by simp +contextual)) ?_)⟩⟩
  simp; linarith

end

theorem likely_isFrob [Integers.Large L] (N : Cover Θ Z) : ∀ᶠ x in likely Θ.primes, ∃ θ, IsFrob N x.1 x.2 θ := by
  have := likely_of_ae (D := Θ.primes) (Q := fun x : PrimePlace L => RegularPlace x.2 ∧ (OnOrbit Θ x.1 x.2 → Nonempty (LiouvilleQuantiles Θ x.1 x.2) ∧
      ∀ {ι κ : Type} [Finite ι] [Finite κ] (f : Mat ι κ) {A}, Θ.field A → IsGeneral x.2 f A)) (by
    filter_upwards [(Nat.cofinite_eq_atTop ▸ Nat.Primes.coe_nat_injective.tendsto_cofinite).eventually (eventually_oneOrbit Θ)] with p h
    filter_upwards [Motives.ae_liesOver Θ.primes p, (placesOver_ac _ p).ae_le ((ae_liouvilleQuantiles Θ p.2.one_lt).and (ae_forall_isGeneral p.2.one_lt (h p.2)))]
      with v o h using ⟨o.hasOrder.regular o.pos, fun k => ⟨h.1 k, h.2 k⟩⟩)
  filter_upwards [this, Reduction.Primes.likely_moved Θ, ThetaPeriods.period Θ.cover.toAbove] with ⟨p, v⟩ ⟨reg, h⟩ moved per
  have orbit : OnOrbit Θ p v := ⟨moved, per _ _⟩
  obtain ⟨⟨Q⟩, gen⟩ := h orbit; let E := N.galExt
  have e {z} (e : Z.pos z = Real.log p) {ι : Type} [Finite ι] {X : L.Sub ι} : Θ.field X → N.act z X = Fr Θ (Real.log p) X := N.apply_eq Θ.cover.toAbove e
  obtain ⟨k, _, _, x, r⟩ := exists_reduction reg (.inl rfl)
  replace r {ι : Type} [Finite ι] (X Y : L.Sub ι) := tendsto_nhds_unique (r (.fst + .snd) (X.prod Y)) (tendsto_rkAt_right ..)
  obtain ⟨g, a⟩ := N.galExt.conjugate_point (N.act (Z.real (Real.log p))) (.refl _) x x fun ι _ X m => by
    rw [e (Z.pos_real _) m]; refine (eq_iff_rk.2 ⟨by simpa using (Fr ..).rk_eq m, ?_⟩).symm
    rw [← Lax.map_prod, r]
    exact (gen _ (Θ.field.prod (X := Fr Θ (Real.log p) X) (Θ.cover.act.mem _ m) m)).1.trans_le (by simp [orbit.period m, ← Lin.Sub.sup_eq_map])
  have agree {ι : Type} [Finite ι] {X : L.Sub ι} (m : N.field X) : rkAt v 0 (.fst + .snd) ((N.act (g * Z.real (Real.log p)) X).prod X) = rk X := by
    have : x (N.act (g * Z.real (Real.log p)) X) = x X := N.act.mul_apply _ _ m ▸ (a m).symm
    exact (r ..).symm.trans (by simp [this, ← Lin.Sub.sup_eq_map])
  refine ⟨g * Z.real (Real.log p), reg, orbit, fun ι _ X m => eq_iff_rk.2 ⟨by simpa using (N.act _).rk_eq m, by simpa using (rk_val_le_rkAt ..).trans (agree m).le⟩,
    by rw [Z.pos_mul, Z.pos_real, show Z.pos g = 0 from g.2, zero_add], fun a b ε z l d => ?_, fun f A m => ?_, fun f X a z per pos m => ?_, agree⟩
  · obtain ⟨μ, _, g, Y, m, s, t⟩ := Q.exists_between p.2.one_lt N.le z l (half_pos d)
    obtain ⟨τ, n, h⟩ := exists_aut_near v N.act.constants_le g m
    exact ⟨τ, n, by linarith [(h a z).2, rkAt_le_rk v b g Y], by linarith [(h b (z.trans l.le)).1]⟩
  · obtain ⟨k, _, _, x, r⟩ := exists_reduction reg (.inr rfl)
    obtain ⟨Ω, _, _, j, τ, e⟩ := E.isGaloisExt.extend (Integers.rich Θ.constants_le) ((x.toPPoint Θ.field).toPartialFieldEmb fun _ _ X Y a b => by
      simpa [Lin.Sub.sup_eq_map] using (tendsto_nhds_unique (gen (.fst + .snd) (Θ.field.prod a b)).2 (r _ _)).le)
    obtain ⟨g, e⟩ := E.action.conjugate τ.toSitedFieldEmbedding.toPoint ((x.toPPoint N.field).push j).toPoint fun _ _ X m => (e (E.fixed_action.le m)).symm
    obtain ⟨A, rfl⟩ := N.field.exists_incl m
    have := congrArg (fun X => rk (X.map f)) (show τ (E g (N.field.incl A)) = j (x (N.field.incl A)) by simpa using (e A).symm)
    rw [← τ.map_map f (E.mem g m), τ.rk_eq (N.field.map (E.mem g m)), ← (E g).map_map f m, (E g).rk_eq (N.field.map m), ← j.map_map, j.rk_eq] at this
    rw [this]; exact r f _
  · exact Q.multiplies (M := ⟨N.field, .refl _, N.act z, fun f X m => by rw [per _ _ m]; rfl⟩) p.2.one_lt
      (fun t => ⟨N.le (Θ.mem t), by simp, (e pos (Θ.mem t)).trans (Fr_theta ..)⟩) f m

end SteinbergRankThree.Gauss.Primes

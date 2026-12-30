import Gln.GaussianModel.FormsAsCovers.MainTheorem.Model.WeakModule.Subquotient

noncomputable section

namespace FormsAsCovers.Summit.Weak
open GaussianFoundations GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Grand.Limit Filter Topology Model Model.Over Set

def eachTerm {K F K' F' : Type} [OpField K] [OpField F] [Consts K F] [OpField K'] [OpField F'] [Consts K' F'] (c : Change K F K' F') :
    Change (UltraPower K late) (UltraPower F late) (UltraPower K' late) (UltraPower F' late) where
  j := UltraPower.map late c.j
  hom := UltraPower.map late c.hom
  const := (UltraPower.mk_surjective late).forall.2 fun a => by simp only [emb_mk, UltraPower.map_mk, c.const]
  shadow := (UltraPower.mk_surjective late).forall.2 fun a s ε p => by
    classical
    choose z e using fun x : UltraPower F late => UltraPower.mk_surjective late x
    choose b large small using fun i => c.shadow (a i) (s.image (z · i)) ε p
    refine ⟨.mk late b, le_of_tendsto_of_tendsto' (UltraPower.tendsto_rank ..) ((UltraPower.tendsto_rank ..).add_const ε) large, fun x m => ?_⟩
    rw [← e x, emb_mk, emb_mk, UltraPower.map_mk, ← map_mul, ← map_mul]
    exact le_of_tendsto_of_tendsto' (UltraPower.tendsto_rank ..) ((UltraPower.tendsto_rank ..).add_const ε) fun i => small i _ (Finset.mem_image_of_mem (z · i) m)

variable {P F L : Type} [Divisors P] [OpField F] [OpField L] {d k : ℕ} {X : Model P d} {Z Y : X.Over} {H : (convex P).Convex} {a v : Deg H} {G : Degrees H} {n : Deg H → ℕ}
  [Consts Z.C F] [Consts Y.C F]

theorem fn_spread (c : Change Z.K Z.F Y.K Y.F) (s) : Y.fn (spread c s) = (eachTerm (eachTerm c)).hom (Z.fn s) := (UltraPower.map_mk (UltraPower.map late c.hom) s).symm

theorem NearlyFixed.spread (c : Change Z.K Z.F Y.K Y.F) (same : ∀ s, c.hom (Z.change.hom s) = Y.change.hom s) {ι : Type} {s : ι → Z.Ring} {ε} :
    NearlyFixed H ε s → NearlyFixed H ε (spread c <| s ·) := fun ⟨τ, m, l, y, small, k⟩ => by
  refine ⟨_, spread_mem c same m, ?_⟩; simp only [fn_spread, OpHom.rank_map]
  refine ⟨l, _, ((eachTerm (eachTerm c)).hom.rank_map y).trans_le small, fun i => (k i).elim fun f e => ⟨c.hom f, ?_⟩⟩
  rw [show Y.embed (c.hom f) = (eachTerm (eachTerm c)).hom (Z.embed f) from ((UltraPower.map_mk ..).trans (congrArg _ (funext fun _ => UltraPower.map_mk ..))).symm, ← _root_.map_mul, ← map_sub]
  exact map_dvd _ e

variable (F Z Y) in
structure Under where
  c : Change Z.K Z.F Y.K Y.F
  same (s : X.F) : c.hom (Z.change.hom s) = Y.change.hom s
  tower (x : Z.C) : emb Z.C F x = emb Y.C F (UltraPower.map late (UltraPower.map late c.j) x)

variable (U : Under F Z Y)

abbrev Rows.under (R : Rows L G n Y.all.sec) : Rows L G n Z.all.sec :=
  ⟨fun a b s => R.act a b (spread U.c s), fun m k => by rw [map_add, R.add (spread_mem U.c U.same m) (spread_mem U.c U.same k)],
    fun g m k => by rw [_root_.map_mul, R.mul g (spread_mem U.c U.same m) (spread_mem U.c U.same k)], fun _ => R.off _, Z.all.one_mem_sub⟩

theorem Rows.dim_under (R : Rows L G n Y.all.sec) (a) : (R.under U).dim a = R.dim a := congrArg (Mx.rk <| R.act a a ·) (_root_.map_one _)

theorem Rows.Kernels.under {R : Rows L G n Y.all.sec} {r} (h : R.Kernels a v r) : (R.under U).Kernels a v r := fun _ m u =>
  (R.dim_under U a).trans_le (h _ (spread_mem U.c U.same m) (u.map _))

theorem Rows.Keeps.under {R : Rows L G n Y.all.sec} {W} (h : R.Keeps W) : (R.under U).Keeps W :=
  ⟨fun c m => by simpa only [_root_.map_one] using h.one c m, fun p q m => h.mem p q (spread_mem U.c U.same m)⟩

abbrev Action.restrict (A : Action G (emb Y.C F)) : Action G (emb Z.C F) where
  n := A.n
  R := A.R.under U
  smul g m := (congrArg _ (funext fun _ => (UltraPower.map late U.c.hom).map_smul' ..)).trans (A.smul g (spread_mem U.c U.same m))
  const a c := by
    simp only [_root_.map_one, U.tower, UltraPower.map_mk, ← A.const]
    exact congrArg _ (funext fun n => (eachTerm U.c).const (c n))
  upper g p := (A.upper g p).mono fun _ h => ⟨by simpa only [Rows.dim_under] using h.1, h.2.under U⟩
  lower g p := (A.lower g p).mono fun _ h => ⟨by simpa only [Rows.dim_under] using h.1, h.2.under U⟩

variable {A : Action G (emb Y.C F)}

theorem Action.Generates.restrict {ω} (h : A.Generates a v ω) : (A.restrict U).Generates a v ω := fun ι _ s N Λ ρ m p z l => by
  rw [Rows.dim_under] at l ⊢
  have := h (fun i => spread_mem U.c U.same (m i)) p z l
  rwa [show range (fun i => Y.fn (spread U.c (s i))) = (eachTerm (eachTerm U.c)).hom '' range (Z.fn <| s ·) from
    (congrArg _ (funext fun i => (UltraPower.map_mk (UltraPower.map late U.c.hom) (s i)).symm)).trans (range_comp ..),
    (eachTerm (eachTerm U.c)).excess] at this
  all_goals first | exact z | exact z.le | exact finite_range _ | exact finite_empty

theorem Cut.restrict {π : Piece F k} {ψ : L →+* F} {R} (h : Cut A π ψ R) : Cut (A.restrict U) π ψ (R.under U) :=
  ⟨h.isConvex, h.lies, by simpa only [_root_.map_one] using h.apart, fun _ _ _ m => h.all (spread_mem U.c U.same m), fun m => h.eq (spread_mem U.c U.same m), h.comm, h.odd⟩

end FormsAsCovers.Summit.Weak

import DeadSemantics
namespace N8Audit.DeadArchive
def signs : ByteArray := (include_str "sign.dat").toUTF8
def coords : ByteArray := (include_str "z.dat").toUTF8
theorem dimensions : signs.size = 688307*40 ∧ coords.size = 688307*40 := by native_decide
end N8Audit.DeadArchive
